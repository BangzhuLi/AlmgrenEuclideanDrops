"""Optional independent PDF / TeX cross-check. Run from the v5.2 project root, with pypdf installed."""
from pathlib import Path as P
from pypdf import PdfReader
import re,json
paper = P('Euclidean-Drops-v5.2.pdf')
p=PdfReader(paper)
dest={x:p.get_destination_page_number(y)+1 for x,y in p.named_destinations.items()}
g={}
for i,x in enumerate(p.pages):
    for a in (x['/Annots'] if '/Annots' in x else []):
        e=a.get_object()['/A'].get('/D','')
        if e.startswith(('read-','list-')):g.setdefault(e,[]).append(i+1)
tex=paper.with_suffix('.tex').read_text(encoding='utf8')
rows=json.loads(P('evidence/map.json').read_text(encoding='utf8'))
out={}
names=[]
for number,m in enumerate(rows,1):
    k=m['id']
    assert k==f'{number:02d}'
    a,b='read-'+k,'list-'+k
    assert g[b]==[dest[a]] and g[a]==[dest[b]],(k,g[a],g[b],dest[a],dest[b])
    out[k]=[dest[a],dest[b]]
    line=next(s for s in tex.splitlines() if s.startswith(r'\idxentry{'+k+'}'))
    ls=re.findall(r'\\texttt\{([^}]*)\}',line.replace(r'\allowbreak{}','').replace(r'\_','_'))
    expected=[]
    for n in m['names']:
        for pre,rep in [('PaperIV4.','P.'),('PaperIV5.','V.'),('PaperIV51.','A.'),('OrderedProjection.','O.'),('Crossing.Papers.EuclideanDrops.','E.'),
                        ('Crossing.Model.','M.'),('Crossing.Jacobian.','J.'),('Crossing.Contact.','')]:
            if n.startswith(pre):
                n=rep+n[len(pre):]
                break
        expected.append(n)
    assert ls==expected,(k,ls,expected)
    names.extend(m['names'])
assert len(out)==82 and len(g)==164 and len(set(names))==673
print('PASS', len(out),'groups', len(g),'links',len(names),'name occurrences',len(set(names)),'distinct indexed declarations')
if P('evidence/Links.json').is_file():
    assert json.loads(P('evidence/Links.json').read_text())==out
    print('Recorded page pairs match.')
