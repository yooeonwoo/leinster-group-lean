# Leinster groups

A finite group is a Leinster group when the orders of its normal subgroups sum to twice the order of the group. This project proves four results in Lean 4.

| Result | Proof idea |
| --- | --- |
| Cyclic groups of perfect order are Leinster. | Subgroup order gives a bijection with the divisors of the group order. |
| A finite abelian group is Leinster exactly when it is cyclic and has perfect order. | In a Leinster group the sum of the orders of the proper normal subgroups equals the group order. If they covered the group, counting their elements with multiplicity would force an exact partition, although all contain the identity. An element outside them generates an abelian group. |
| A nonabelian Leinster group exists. | Take the product of the dihedral group of order six and the cyclic group of order five. Taking sixth powers separates the factors in every subgroup. The normal subgroup orders sum to 10 × 6 = 60. |
| The dihedral group of order $2n$ is Leinster exactly when $n$ is odd and perfect. | For odd $n$, a normal subgroup containing a reflection contains every reflection. The remaining normal subgroups are the subgroups of the rotations. For even $n$, the group has a noncyclic abelian quotient of order four. |

The statements and definition come from `FormalConjectures/Wikipedia/LeinsterGroup.lean` at revision `f606af160664c5a10952e9a957b100a1cd45bbeb`. The source cites Tom Leinster, *Perfect numbers and groups* (2001). [arXiv:math/0104012](https://arxiv.org/abs/math/0104012)

## Verification

`Challenge.lean` contains the upstream definition and the four theorem statements with deliberate `sorry` placeholders. `comparator.json` selects the four theorem names with `"definition_names": []`. `Solution.lean` imports the independently written proofs through `LeinsterGroup.lean`.

Run `lake build` and `lake env leanchecker Solution`. On Linux, `bash scripts/verify-comparator.sh` runs Comparator with the bundled NanoDa and con-ron kernels in addition to Lean’s kernel. The local verification transcript is in `.lake/verification.txt`.

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`OpenAI Codex in Orca`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
