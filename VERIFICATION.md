# Verification

No result depends on a numerical computation. Verification consists of the process-separated AI reviews indexed in [audit/exams/README.md](audit/exams/README.md), a deterministic build of the paper and, since version 1.1.0, a Lean 4 formalization of parts of the proofs.

## Build

```sh
make          # builds paper/main.pdf with pdfLaTeX
make check    # checks every tracked file against MANIFEST.sha256
```

The build is deterministic: two consecutive builds of the candidate produced byte-identical PDFs.

## Lean formalization

Run `make lean` to build the formalization in `lean/` (Lean v4.36.0, Mathlib pinned in `lean/lake-manifest.json`) through the same script as CI, `lean/scripts/build.sh`, which fails on any warning; it then prints the axioms of every audited declaration (`lean/GaussEqAudit.lean`) and compares the report with [`evidence/lean-axioms.txt`](evidence/lean-axioms.txt), printing a MATCH line. The pinned report is the `lean-axioms` artifact of CI run [51519036833](https://github.com/jeff-kline/gaussian-equivalence-matrix-denoising/actions/runs/51519036833) on commit c04ea5a (the tip of the `lean` branch, merged into `main` by commit 8c81354). It has 25 lines: the 24 audited theorems and a setup check, each depending only on `propext`, `Classical.choice` and `Quot.sound`.

## Pinned output

| File | SHA-256 |
|---|---|
| paper/main.pdf (version 1.1.0 candidate) | 155081c3f382094a8ae505f420e06a0f0535132335263c5151fed96ae1970a0e |
| paper/main.pdf (version 1.0.0 living copy, with the version DOI) | 8f04d269155af90519e91820b31249b353b0daa6b7b0163afd6d019573140963 |
| paper/main.pdf at tag `v1.0.0` | 3e1f47a827a11da7adadcf8b63ae640265017812e4855ac97e828cc6934658ea |

A clean `git archive v1.0.0` extraction rebuilt the tagged PDF with the pinned hash.
