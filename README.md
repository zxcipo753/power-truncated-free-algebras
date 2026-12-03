# Admissibility and dimension in power-truncated free algebras

Peiwei Wu and Qian Peng · Corresponding author: Qian Peng

**Cite this paper**

Wu, P., & Peng, Q. (2026). *Admissibility and dimension in power-truncated free algebras* (Version 1.0.0) [Preprint]. Zenodo. [https://doi.org/10.5281/zenodo.24747925](https://doi.org/10.5281/zenodo.24747925)

[Read the manuscript](paper/manuscript.pdf) · [LaTeX source](paper/manuscript.tex) · [Mare's original question](https://mathoverflow.net/q/393302) · [Higher-generator disproof](platform/proofs/mo-393302.lean)

The paper studies the quotient of a free associative algebra by powers of its fixed generators and one additional relation. The choice of fixed generators matters even after a change of variables puts a quadratic relation into normal form.

| Mathematical result | Evidence in this package |
| --- | --- |
| Invertible binary quadratic relator: projective orbit criterion and a finite gcd formula for each Hilbert coefficient | Written proof in Section 2 |
| Rank-one quadratics: admissibility at every equal cutoff | Written proof in Section 2; formal constructions in FactorizedQuadratic and SquareObstruction |
| Equal cutoffs and the relation xy = P(y) + Q(y)x with P and Q divisible by y² | Written proof in Section 3; MagicDimension proves the exact dimension for P = ay² and Q = by² |
| Unequal cutoffs in the scalar family | Written proof in Section 3 |
| At least three generators, and the two-generator case without a quadratic term | Written proof in Section 4; formal theorems in HigherVariableBridge and NoQuadratic |
| Cubic perturbation of the commutator | Written proof in Section 5; matrix witness in CubicCommutatorObstruction |

## Reproducing the Lean checks

The 26 modules in lean/ use Lean 4.19.0 with Mathlib at c44e0c8ee63ca166450922a373c7409c5d26b00b. From a Mathlib checkout at this commit, run lake exe cache get. With the matching Lean and Lake on PATH, run the following from this repository:

    python3 verify.py /path/to/mathlib4

The script checks the revision and version and builds the modules in a fresh temporary directory. The [replay log](verification/replay-4.19.0.txt) records the results.

The separate platform/ files reproduce the statement and disproof submitted to Left to Solve. These use Lean 4.33.1 and the Formal Conjectures environment at 9097e2f90e66d2f6244209cb1c07f7120d17ec53. The platform statement contains a placeholder for the assertion being refuted. The proof derives its negation, and the official local checker reported only propext, Classical.choice and Quot.sound for OMA.disproof. See [the proof verdict](verification/proof-verdict.json) and [the statement verdict](verification/statement-verdict.json). The platform submission addresses the higher-generator question.

## Attribution

The worked examples and the proposed dimension for the first example are due to Mare. Prior work on twists, preprojective algebras, truncated polynomial extensions and filtered growth is discussed in the manuscript.

Peiwei Wu set the research direction and contributed to the framing of the manuscript. Qian Peng organized the research and revision. Codex assisted with the mathematical derivations, literature searches, construction and testing of the Lean proofs, and drafting and editing of the text.

## Independent check of the Hilbert function

Run python3 verification/check_hilbert.py from the repository root. The script compares the formula in Proposition 2.2 with direct row reduction on the original noncommutative relations in each degree. It checks 10,800 coefficients over the fields of orders 2, 3 and 5, with cutoffs from 2 to 4 and degrees from 0 to 7. It also checks the Jordan example over the rationals through degree 8. The recorded output is in verification/hilbert-audit.txt. Proposition 2.2 and its eventual-dimension consequence have written proofs in the manuscript.

## License

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean and Python code is licensed under [Apache 2.0](LICENSE).
