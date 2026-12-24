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
| paper/main.pdf | 5fe15bfa94b25772d6de8a0abe3cc60093fab7411ec15f263e7d601fd13346df |
