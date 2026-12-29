# Almgren’s Convexity Problem and Sharp Stability for Euclidean Drops

**Paper I v5.2 · Bangzhu Li · Lean 4.36.0 migration branch**

The [original paper, specification audit, index and Lean 4.34.0 evidence](https://github.com/BangzhuLi/AlmgrenEuclideanDrops/tree/33d04d67e8e409ecb247524786fd820aa2f04d76) remain available at the publication commit. The checks here must be run afresh for Lean 4.36.0.

The proof development has 704 project modules. `PaperIV51` imports the statements and proofs of all four main theorems. `Solution.lean` gives six entry points for these theorems, including the sharpness statement and the bounded-target conclusion. `Challenge.lean` is an independent Mathlib-only specification with placeholders for Comparator. The proof modules do not import Challenge. `CrossingQuestion` records definitions and a conjecture from the introductory motivation. It does not prove the conjecture.

AI systems generated the manuscript and proofs under the author's direction. The author understands the combinatorial motivation and has not independently verified or understood the analytic proofs.

## Reproduce the checks

```sh
python3 checks/verify.py --source
lake exe cache get $(cat checks/imports.txt)
lake build PaperIV51 CrossingQuestion Solution
lake build Challenge
lake env lean --stdin < checks/Text.lean.in > signatures.log
lake env lean --stdin < checks/AuditQuestion.lean.in > question.log
lake env lean --stdin < checks/Audit.lean.in > replay.log
python3 checks/verify.py
```

The audit programs read the compiled declarations, follow their dependencies and replay them in an empty kernel environment. Archived upstream source files under External have a .orig suffix. See the [source lock](External/source-lock.json) and [upstream license](External/LICENSE).

## Scope and licensing

The six comparisons in [comparator.json](comparator.json) concern Euclidean surface tension only. Their precise hypotheses and conclusions are in [Challenge.lean](Challenge.lean). The [alignment notes](formalization.yaml) identify the result in the paper corresponding to each comparison. Proof replay is separate from checking the fidelity of the English statements, the literature, or priority.

Bangzhu Li licenses the original material in this snapshot, including the original Lean code and scripts, under [CC BY 4.0](LICENSE). Credit Bangzhu Li and identify the repository and revision used. The cited paper is also licensed under CC BY 4.0.

Third-party material retains its own licensing. The archived OpenAI sources and the code adapted from them in OAI, and the Mathlib material adapted in LiMath/Measure/Source.lean, retain their Apache-2.0 notices. The adaptations include module headers and changes for this project. See [External/LICENSE](External/LICENSE), the source headers and [the upstream revisions](formalization.yaml). Dependencies fetched by Lake retain their respective licenses.
