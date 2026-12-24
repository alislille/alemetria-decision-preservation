# Alemetria: Decision Preservation

Lean formalization of the exact threshold for preserving decisions when a binary observation system is replaced. The research is by Alisa Vladimirovna Blinkova. The associated preprint is *Точный порог сохранения решений при замене двоичных систем наблюдения* ([DOI 10.5281/zenodo.25166011](https://doi.org/10.5281/zenodo.25166011)). The immutable initial software release is [DOI 10.5281/zenodo.25597152](https://doi.org/10.5281/zenodo.25597152).

## Mathematical scope

The observation systems have the same finite nonempty set of named histories and a common positive finite binary width `d`. Repeated rows are allowed. On every subset of at most `r` histories, the two systems are compared by a coordinate permutation and an independent optional bit inversion for each coordinate. A group is compatible at error budget `q` if there is a binary observation at Hamming distance at most `q` from every member of that group.

For every nonnegative integer budget bound `t`, the result gives the least order `r` sufficient for equality of the families of compatible groups for all `q ≤ t`. It establishes both directions, including explicit counterexamples below the threshold. In Lean this threshold is `L d t`, the greatest eligible order; eligibility requires an even `k ≥ 2`, `2^(k-2) ≤ d` and `a k ≤ t`, with the exact light-configuration quantity `a k` given by the weighted binomial sum over indices `j` congruent to `k/2+1` modulo 2, using weight `min(j,k-j)` and divisor `2k`. The divisibility and exact integer quotient are justified by `light_exact`.

The decision interpretation concerns mutual transfer for arbitrary finite nonempty action sets and admissibility relations allowing at least one action for each history. It is not a claim about a fixed or restricted action dictionary. The individual target declarations are components and equivalent presentations of the results, not eight distinct new theorem claims.

| Declaration (existing namespace `P102`) | Scope |
| --- | --- |
| `light_exact` | Exact integer light-configuration quantity; no rounding loss |
| `sharp_witness` | Constructive counterexample for each eligible order above the comparison order |
| `theorem1` | Theorem 1: greatest eligible order and least sufficient order |
| `exact_threshold` | Exact characterization of the minimum sufficient order |
| `sufficient_iff` | Sufficiency if and only if the comparison order reaches the threshold |
| `transfers_iff` | One-way transfer and reversed inclusion of compatible-group families |
| `decision_equiv` | Mutual transfer condition equivalent to family preservation |
| `decision_threshold` | Corresponding exact minimum order for decision preservation |

The eleven proof modules and their 39 publicly named theorems are preserved, as are 17 private supporting lemmas. Separately, `Audit` contains the axiom audit and two finite regression checks of the evaluations recorded in the original release.

## Reproduction

This candidate uses Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`; the complete dependency manifest is pinned in `lake-manifest.json`. The adaptation uses module headers, public imports, an explicit import for one Mathlib declaration, a stable shared name for the existing decidability instance, and two equivalent kernel-checked regression statements in Audit. The mathematical proof bodies and theorem statements of the eleven proof modules are unchanged. The final candidate passed the complete Lake build, a fresh Lean replay of the Solution (direct exit 0), and the axiom audit of all 39 public theorems. A separate clean reproduction, designed and reviewed independently, checked all eight exact target types, all 56 named theorems (including 17 private lemmas), and 175 own constants; its fresh kernel replay also exited successfully. Only the standard Lean axioms were reported.

```sh
lake build
lake env leanchecker --fresh DecisionPreservationSolution
```

`DecisionPreservationChallenge` is the independent statement specification, and `DecisionPreservationSolution` imports the complete proof corpus. `comparator.json` selects the eight declarations above. Placeholder proofs occur only in Challenge and are not imported by Solution. These local checks are distinct from the external registry and scientific peer review.

The mathematical research is credited to Alisa Vladimirovna Blinkova. Generative AI assisted with Lean proof development, the formalization and technical adaptation. The software is licensed under Apache-2.0; the cited preprint is not licensed by this software license.
