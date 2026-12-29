"""Check the migration's statement inventory and replay receipts. Run at repository root."""
from pathlib import Path
import json
import re
import sys

def read(path):
    return Path(path).read_text(encoding="utf-8")

def check(cond, msg):
    if not cond:
        raise SystemExit(msg)

cfg = json.loads(read("comparator.json"))
names = cfg["theorem_names"]
challenge = read("Challenge.lean")
solution = read("Solution.lean")
check(len(set(names)) == len(names) == 6, "Expected six distinct endpoints")
check(re.findall(r"^public import (\S+)", challenge, re.M) and
      all(x.startswith("Mathlib.") for x in re.findall(r"^public import (\S+)", challenge, re.M)),
      "Challenge imports")
check(challenge.count("by sorry") == 6 and "by sorry" not in solution, "Endpoint placeholder mismatch")
check(re.sub(r"^  PaperIV5[1]?\..*$", "  by sorry",
             solution.replace("public import PaperIV51\n", ""), flags=re.M) == challenge,
      "Challenge and Solution differ outside the import and proof lines")
check(["AlmgrenDrops." + t for t in re.findall(r"^theorem (\w+)", challenge, re.M)] == names,
      "Comparator name mismatch")
for full in names:
    t = full.split(".")[-1]
    part = solution.split("theorem " + t + " ", 1)[1].split("\n\n", 1)[0]
    header, proof = part.rsplit(":=", 1)
    module = proof.strip().split(".")[0]
    check(module in ["PaperIV5", "PaperIV51"] and proof.strip().startswith(module+"."+t+" "), full)
    target = read(module + ".lean").split("theorem " + t + " ", 1)[1]
    compact = lambda s: " ".join(s.split())
    check(compact(target).startswith(compact(header)+" :="), "Header drift at " + full)

indexed = read("checks/Text.lean.in")
checks = re.findall(r"^#check @?(\S+)", indexed, re.M)
axioms = re.findall(r"^#print axioms (\S+)", indexed, re.M)
check((len(checks),len(set(checks)),len(axioms)) == (684,673,38), "Paper I index size")
print("SOURCE PASS: six endpoints, 684 references, 673 distinct declarations")
if "--source" in sys.argv:
    sys.exit(0)

sigs = read("signatures.log")
audit = read("replay.log")
question = read("question.log")
for log in [sigs,audit,question]:
    check(not any(x in log for x in ["error:", "sorryAx", "declaration uses 'sorry'"]), "Invalid proof or diagnostics")
seen = re.findall(r"^@?([^\s']+)", sigs, re.M)
check([x for x in seen if x in set(checks)] == checks, "Printed indices do not match the paper")
check(re.findall(r"^'([^']+)' depends on axioms:", sigs, re.M) == axioms, "Axiom report mismatch")
proofs = re.findall(r"^REPLAYED (\S+)$", audit, re.M)
objects = re.findall(r"^CHECKED (\S+)$", audit, re.M)
check((len(proofs),len(objects)) == (602,71) and set(proofs+objects) == set(checks),
      "Replayed declarations do not match the index")
check("KERNEL PASS 602 proofs, 71 objects." in audit, "Missing kernel receipt")
check("KERNEL PASS 0 proofs, 6 objects." in question and
      re.findall(r"^CHECKED CrossingQuestion\.(\S+)$", question, re.M) ==
      ["Family", "pathEdge", "ContainsPath", "ex", "HasConstant", "ProjectionConjecture"],
      "Question statement mismatch")
print("INDEX PASS: 602 proofs, 71 objects, 38 axiom reports and six separate question definitions")
