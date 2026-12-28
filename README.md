# Almgren’s Convexity Problem and Sharp Stability for Euclidean Drops

Bangzhu Li · Paper I v5.2 · 28 December 2026

We study convexity and stability of drops of prescribed volume under a finite convex coercive potential with Euclidean surface tension. This repository contains both editions of the paper, the Lean 4.34.0 formalization, and scripts for checking the statements and replaying their dependencies.

| Material | Contents |
| --- | --- |
| [Reading copy](reading/Euclidean-Drops-v5.2-Reading.pdf) · [TeX](reading/Euclidean-Drops-v5.2-Reading.tex) | 56 pages, with the four main theorems and proofs |
| [Indexed paper](Euclidean-Drops-v5.2.pdf) · [TeX](Euclidean-Drops-v5.2.tex) | 61 pages, with links to the index of formal statements |
| [Hexagon source](hexagon/main.tex) | pdfLaTeX edition with the same mathematical text |
| [Specification audit](Specification.md) | Hypotheses, definitions, quantifiers and equality cases |
| [Interactive Lean index](Paper-I-v5.2-Lean-Audit.html) | Download and open locally for a searchable Chinese-language guide to the proof sources |
| [Replay log](evidence/Audit.log) · [Statement hashes](evidence/statement-sha256.json) | Kernel replay results and comparison with earlier versions |

AI systems generated the mathematics, proofs and manuscript under the direction of the named author. The author has not independently checked the arguments and does not claim personal understanding of the proofs.

Open the HTML in a browser without a network connection. Choose a bracketed group from [01] through [82], search for a Lean name, or filter by the proof of one theorem. Each entry contains its printed type, corresponding source and the location in this tree. The electronic index connects passages to groups of results. It does not parse English sentences as Lean. The introductory overview points forward to the proofs and the historical discussion cites external literature.

## Reading order

The abstract and Section 1 state the Euclidean problem. Pages 2–4 contain the four results and their conventions. Section 1.7 on page 6 gives a notation key. Section 1.8 on page 7 is optional. Section 8 distinguishes open directions from the formal results. The indexed copy has the concordance on pages 56–60. Both versions contain the authorship disclosure on page 55.

## Specification audit

Read Specification.md for the exact conventions, quantifier order, equality cases and hypotheses. The original four formal endpoints in PaperIV4.lean and the expansions in PaperIV5.lean are byte-for-byte unchanged from v5.0. PaperIV51.lean gives the geometric definitions and proofs of their equivalence. OrderedProjection.lean checks the finite calculation behind the motivation. All five paper modules and both replay scripts are byte-identical to v5.1. The names PaperIV4, PaperIV5 and PaperIV51 are retained to keep the proof history intact. Text.lean and the concordance use the new manuscript and numbering.

| Theorem | Full entry point used to compute dependencies |
| --- | --- |
| 1.1 | PaperIV51.drops_expanded |
| 1.2 | PaperIV5.shape_check |
| 1.3 | PaperIV5.quadratic_check and PaperIV5.sharp_check |
| 1.4 | PaperIV51.stationary_expanded and PaperIV51.bounded_target_expanded |

## Reproduce

Use a short writable path, Python 3.10 or newer, Git, Lean 4.34.0 and the Mathlib revision locked in lake-manifest.json. Start in the directory containing this file. The first two commands check the archived material without compiling Lean. The second needs pypdf.

~~~sh
python verify.py --manifest-only
python check_index.py
~~~

Build the dependencies and the project. Omit the cache command to build the dependencies from source. The first build requires the pinned dependencies locally or a working network connection.

~~~sh
lake exe cache get
lake build
lake env python verify.py
~~~

The full command recompiles the five paper modules and checks all statements. It also visits every indexed declaration and replays its dependency closure into an empty environment of the Lean kernel. To check the paper modules and signatures while skipping the full dependency replay, use the following after the same build.

~~~sh
lake env python verify.py --spec-only
~~~

Generated object files, local-check/, question-graph.tsv and graph.tsv at the root are working outputs. The archived evidence is in evidence/. A separate TeX build can be made with Tectonic 0.17.0. Keep the archived inputs intact for manifest verification and use a working copy for edits or a new TeX build.

## Open problem

CrossingQuestion.lean states the open problem in Section 1.8, page 7. The optional standalone/CrossingProjection.lean combines the two introductory modules into one file for separate use with Mathlib. Do not import this copy alongside the originals. AuditQuestion.lean separately replays six definitions, with no proof target. Its 16,142 constants overlap the principal audit and must not be added to that count. It neither proves nor assumes the conjecture. Section 8 records directions for future work. No new conjecture enters the hypotheses of any theorem.

## Evidence and limits

- Audit.log records the replay of 602 proofs, 69 definitions and abbreviations, and two structures. The transitive closure contains 64,412 constants, including 3,254 from the project. The whitelist contains propext, Classical.choice and Quot.sound. The audit rejects unsafe and partial dependencies, checks theorem types and proof terms, and compares object types and supplied values.
- graph.tsv lists local dependencies. counts.json gives reachability from the six entry points above. Their union reaches 649 indexed statements. Another 24 were checked separately, including the 16 projection declarations.
- Text.lean contains the TeX excerpts as comments and 684 executable references to 673 distinct declarations. Text.log includes 38 axiom reports. Long types and proof terms are printed with pp.deepTerms and pp.proofs enabled. Usual Lean notation and implicit arguments still apply.
- anchors.json maps names to source line ranges. map.json and Links.json relate proof groups, TeX passages and indexed PDF pages. statement-sha256.json records the four unchanged theorem environments. OriginalAudit.log, original-graph.tsv, source.json and source-recheck.log are historical L40 evidence.
- The rebuild of all five paper modules used pinned compiled dependencies for L40 and Mathlib. A separate full kernel replay used the already compiled, source-identical v5.1 paper modules and the same dependencies. The replay checked the dependency closure in a fresh environment. This is the same Lean implementation. The evidence covers Lean kernel checking only. It supplies no external kernel, Palomar, human peer review or originality certification. The source tree does not contain dependency caches or binaries.
- The OAI directory includes adaptations of openai/math at revision 25d68c071b4859f800ddbe07a3d51f37830104d2. See External/LICENSE, External/source-lock.json and the source headers.

## Attribution and licensing

The paper, including the reading and indexed editions and their TeX sources, is by Bangzhu Li and is distributed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). This statement applies to the manuscript. Retain the source notices in the Lean development, including the Apache 2.0 notices for adaptations of openai/math and Mathlib. See [External/LICENSE](External/LICENSE), [External/source-lock.json](External/source-lock.json) and [LiMath/Measure/Source.lean](LiMath/Measure/Source.lean).
