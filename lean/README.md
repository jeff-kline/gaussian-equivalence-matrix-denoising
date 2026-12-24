# Lean formalization

Lean 4 (v4.36.0) with Mathlib, pinned in `lake-manifest.json`. The repository's [README](../README.md) lists, result by result, what is formalized and which hypotheses the formal statements take; this file only describes the layout.

- `GaussEq/TwoTerminal.lean`, `Compose.lean`, `Letters.lean`, `Restricted.lean`, `Recovery.lean`, `Decomposition.lean`: two-terminal graphs, series and parallel composition, letters and words, and the structure and decomposition theorems for Theorem 4.
- `GaussEq/Overlap.lean`, `Classify.lean`, `ClassifyAux.lean`: overlaps of a letter with a word and the classification behind rule (ii) of Theorem 4.
- `GaussEq/Entrywise.lean`, `EntrywiseAux.lean`: overlaps of a factor with a scalar graph and the classification behind rule (i) of Theorem 4.
- `GaussEq/Correction.lean`, `PosteriorMean.lean`, `SpectralPositivity.lean`: the correction algebra, the regularity of the posterior mean and two steps of the positivity argument, for Theorem 1.
- `GaussEq/PCAAlgebra.lean`, `Criterion.lean`: the hypothesis algebra and the sequential-limit criterion, for Corollary 3.
- `GaussEq.lean`: the library root; it imports every module above, the two auxiliary ones through the files that use them.
- `GaussEq/Basic.lean`: the shared Mathlib import and a setup check of the toolchain.
- `GaussEqAudit.lean`: prints the axioms of every audited declaration.
- `scripts/build.sh TARGET`: the build used by CI and by `make lean`; it fails on any warning and caps the saved log, using `scripts/build-log.awk`.
- `scripts/compare_statements.py`: compares theorem statements with a frozen copy; it was used while several provers worked in parallel.

Build from the repository root with `make lean`. The CI workflow is `../.github/workflows/lean.yml`.
