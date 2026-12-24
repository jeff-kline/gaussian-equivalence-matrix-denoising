# Verification

No result depends on a numerical computation, and there is no formal proof. Verification consists of the process-separated AI reviews indexed in [audit/exams/README.md](audit/exams/README.md) and a deterministic build of the paper.

## Build

```sh
make          # builds paper/main.pdf with pdfLaTeX
make check    # checks every tracked file against MANIFEST.sha256
```

The build is deterministic: two consecutive builds of the candidate produced byte-identical PDFs.

## Pinned output

| File | SHA-256 |
|---|---|
| paper/main.pdf (living copy, with the version DOI) | 8f04d269155af90519e91820b31249b353b0daa6b7b0163afd6d019573140963 |
| paper/main.pdf at tag `v1.0.0` | 3e1f47a827a11da7adadcf8b63ae640265017812e4855ac97e828cc6934658ea |

A clean `git archive v1.0.0` extraction rebuilt the tagged PDF with the pinned hash.
