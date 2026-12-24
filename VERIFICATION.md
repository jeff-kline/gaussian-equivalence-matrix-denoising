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
| paper/main.pdf | 5a6c2340dea7a71efe518e986c5b25e80c1d08211ae3687ff69c308a01bdda0d |
