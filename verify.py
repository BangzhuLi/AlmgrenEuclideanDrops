"""Check the byte manifest and, after lake build, run the v5 proof checks."""
import hashlib,json,os,re,subprocess,sys
from pathlib import Path
from shutil import which
root=Path(__file__).resolve().parent
os.chdir(root)
def require(ok,msg):
    if not ok:raise SystemExit(msg)
checks=(root/'SHA256SUMS').read_text(encoding='utf8').splitlines()
for line in checks:
    expected,rel=line.split('  ',1);p=root/rel
    require(p.is_file() and p.resolve().is_relative_to(root),f'Invalid input {rel}')
    require(hashlib.sha256(p.read_bytes()).hexdigest()==expected,f'SHA-256 mismatch for {rel}')
print('SHA-256 PASS',len(checks),'files')
def read(f):return json.loads((root/'evidence'/f).read_text(encoding='utf8'))
idx=read('anchors.json'); rows=read('map.json')
text=(root/'Text.lean').read_text(encoding='utf8')
tex=(root/'Euclidean-Drops-v5.2.tex').read_text(encoding='utf8')
ids=[b['id'] for b in rows]
require(ids==[f'{i:02d}' for i in range(1,83)],'Group ordering')
for marker in ['proofref','idxentry']:
    require(re.findall(r'\\'+marker+r'\{(\d+)\}',tex)==ids,marker)
require([k for b in rows for k in b['names']]==re.findall(r'^#check @(\S+)',text,re.M),'TeX / Lean group list')
require(set(idx)=={k for b in rows for k in b['names']} and len(idx)==673,'Index mismatch')
require(sum(v[1]=='thm' for v in idx.values())==602,'Theorem count')
for row in rows:
    require(r'\proofref{'+row['id']+'}' in tex.splitlines()[row['line']-1], 'Incorrect section link '+row['id'])
    require(row['tex'] in re.sub(r'\\proofref\{\d\d\}', '', tex), 'Printed passage mismatch '+row['id'])
for name,(mod,kind,start,end) in idx.items():
    source=(root/(mod.replace('.','/')+'.lean')).read_text(encoding='utf8').splitlines()
    require(name.split('.')[-1] in '\n'.join(source[int(start)-1:int(end)])[:900], 'Declaration location '+name)
theorems=re.findall(r'\\begin\{theorem\}.*?\\end\{theorem\}',tex,re.S)
require([hashlib.sha256(x.encode()).hexdigest() for x in theorems]==read('statement-sha256.json')['sha256'],'Theorem statement hashes')
short=(root/'reading'/'Euclidean-Drops-v5.2-Reading.tex').read_text(encoding='utf8')
strip=lambda x:re.sub(r'\\proofref\{\d\d\}','',x)
require([strip(t) for t in theorems]==re.findall(r'\\begin\{theorem\}.*?\\end\{theorem\}',short,re.S),'Reading theorem mismatch')
require(strip(tex.split(r'\label{sec:intro}')[1].split(r'\section*{Index of formal statements}')[0].rsplit(r'\clearpage',1)[0]).replace('The small bracketed numbers can be skipped. They point to the\nformal concordance and are independent of the mathematical numbering.\n\n','').strip()==short.split(r'\label{sec:intro}')[1].split(r'\begin{thebibliography}')[0].rsplit(r'\clearpage',1)[0].strip(),'Reading argument mismatch')
def abstract(s):
    return s.split(r'\begin{abstract}',1)[1].split(r'\end{abstract}',1)[0]
require(abstract(tex)==abstract(short),'Reading abstract mismatch')
require(tex.split(r'\begin{thebibliography}')[1]==short.split(r'\begin{thebibliography}')[1],'Reading bibliography mismatch')
require(len(re.findall(r'\\bibitem\{',tex))==15,'Check the bibliography')
require('For every $n\\ge1$, set $k=n+1$.' in tex and 'The inner limit exists for each $r\\ge k$' in tex,'Check the open question')
def validate_text(result):
    require('error:' not in result and 'sorryAx' not in result,'Failed type checks')
    expected=[n for b in rows for n in b['names']]
    require(re.findall(r'^@?([^\s\']+)',result,re.M)==expected,'Type list mismatch')
    q=[n for n in idx if n.startswith(('PaperIV','OrderedProjection.')) and idx[n][1]=='thm']
    require(re.findall(r"^'([^']+)' depends on axioms:",result,re.M)==q and len(q)==38,'Axiom report mismatch')
validate_text((root/'evidence'/'Text.log').read_text(encoding='utf8'))
def validate_output(result):
    require(re.findall(r'KERNEL PASS 602 proofs, 71 objects\.',result),'Missing replay success')
    for v,tag in [('thm','REPLAYED'),('other','CHECKED')]:
        expected={name for name,meta in idx.items() if (meta[1]=='thm')==(v=='thm')}
        require(set(re.findall('^'+tag+r' (\S+)$',result,re.M))==expected,f'{tag} name mismatch')
    for word in ['sorryAx','error:','unknown constant','unapproved axiom']:
        require(word not in result,'Failure in replay log')
validate_output((root/'evidence'/'Audit.log').read_text(encoding='utf8'))
def validate_question(result):
    require('KERNEL PASS 0 proofs, 6 objects.' in result,'Question definitions not checked')
    required=['Family','pathEdge','ContainsPath','ex','HasConstant','ProjectionConjecture']
    require(re.findall(r'^CHECKED CrossingQuestion[.](\S+)$',result,re.M)==required,'Incorrect question declarations')
    require('sorryAx' not in result and 'error:' not in result,'Question check failed')
validate_question((root/'evidence'/'AuditQuestion.log').read_text(encoding='utf8'))
print('INDEX PASS 82 groups, 602 proofs, 71 objects')
if '--manifest-only' in sys.argv:
    print('Checked stored evidence only. No Lean process was run.')
    sys.exit(0)
require(which('lean') is not None,'Use lake env python verify.py from the unpacked directory')
version=subprocess.check_output(['lean','--version'],encoding='utf8')
require('version 4.34.0,' in version,version)
checkdir=root/'local-check'
checkdir.mkdir(exist_ok=True)
env=os.environ.copy()
env['LEAN_PATH']=os.pathsep.join([str(root/'.lake/build/lib/lean'),*[p for p in env.get('LEAN_PATH','').split(os.pathsep) if p and Path(p).resolve()!=root],str(root)])
def run(stem,extra=()):
    out=checkdir/(stem+'.log')
    args=['lean','-j','4',*extra,str(root/(stem+'.lean'))]
    print('Running',stem,flush=True)
    with out.open('wb') as f:
        code=subprocess.call(args,env=env,cwd=root,stdout=f,stderr=subprocess.STDOUT)
    result=out.read_text(encoding='utf8',errors='replace')
    require(code==0 and 'error:' not in result and 'sorryAx' not in result and 'declaration uses' not in result,str(out)+' failed')
    return result
run('PaperIV4',('-o',str(root/'PaperIV4.olean')))
run('PaperIV5',('-o',str(root/'PaperIV5.olean')))
run('PaperIV51',('-o',str(root/'PaperIV51.olean')))
run('OrderedProjection',('-o',str(root/'OrderedProjection.olean')))
run('CrossingQuestion',('-o',str(root/'CrossingQuestion.olean')))
validate_text(run('Text'))
if '--spec-only' in sys.argv:
    print('SPEC PASS. Rebuilt all five paper modules and checked the printed signatures. Full dependency replay skipped.')
    sys.exit(0)
validate_question(run('AuditQuestion'))
result=run('Audit')
validate_output(result)
print(result.strip().splitlines()[-1])
