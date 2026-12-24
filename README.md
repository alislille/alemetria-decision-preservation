# Alemetria: Decision Preservation
Machine-checked formalization of the exact threshold for preserving decisions under replacement of binary observation systems, developed in the Alemetria research programme. Associated preprint: A. V. Blinkova, *Точный порог сохранения решений при замене двоичных систем наблюдения* (13 December 2026).

## Formalized results
The repository contains 39 publicly named theorems, supported by 17 private lemmas in 11 proof modules. For arbitrary positive table width and nonnegative integer error budget, the least order of local comparison sufficient to preserve the families of compatible groups for all budgets up to the given bound equals the explicit maximum in Theorem 1. Both sufficiency and necessity are proved.

The main theorem (Theorem 1 of the associated preprint) establishes the least universally sufficient comparison order. The proof also formalizes the following mathematical results:
- Characterization of local isometry by column-type multiplicities: `P102.iso_iff`.
- Alternating parity structure and width bound for a minimal obstruction: `P102.minimal_kernel`, `P102.kernel_width`.
- Exact light-configuration radius and sharp counterexamples: `P102.light_center`, `P102.cover_bound`, `P102.light_exact`, `P102.sharp_witness`.
- Universal sufficiency and necessity: `P102.upper`, `P102.lower`.
- `P102.theorem1` — exact threshold as a greatest eligible order and least sufficient order.
- `P102.exact_threshold` — equality characterization.
- `P102.decision_threshold` — the corresponding criterion for decision preservation.

## Reproduce the verification
Lean 4.33.1; Mathlib v4.33.1, commit `0df444a360eaa60ab8c11dca51a86af692955474`.

On Linux with Lean, Lake, leanchecker, Git and Python 3:
```sh
sha256sum -c SHA256SUMS
bash check.sh --fresh
```

With a pre-installed pinned Mathlib environment:
```sh
MATHLIB_ROOT=/path/to/mathlib4 bash check.sh --fresh
```
The runner checks the dependency pins, compiles the twelve source files in a new empty directory, audits the axioms of all 39 public theorems, and rechecks the proof terms using leanchecker. On 24 December 2026 all checks completed successfully (exit code 0). The verification log is in `verification/control_2026-12-24.log`.

## Files
- `src/`: Lean definitions and proofs.
- `pins/`: fixed dependencies and source provenance.
- `DEVIATIONS.md`: correspondence between the mathematical statement and the formalization.
- `verification/`: reproducibility evidence.
- `README_RU.md`: detailed instructions in Russian.

Developed within the Alemetria research programme. Mathematical research: A. V. Blinkova. The Lean formalization was developed with AI assistance.

## License
The code in this repository is licensed under Apache 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE). The associated preprint and unpublished research corpus are not covered by this license.
