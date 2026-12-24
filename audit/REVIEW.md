# Proof review · 23 December 2026

> **Note (23 December 2026).** This record describes reviews of an earlier draft. Its section numbers refer to that draft; in the released paper, draft 4.1 and 5.1 are 3.3 and 5.2, draft 4.2 is 5.1, draft 5.3 is 5.4, and draft 3.3 is 3.4. The later examinations are indexed in [exams/README.md](exams/README.md).

This record describes AI-assisted mathematical checks. Different models may share errors. A human expert has yet to review the paper.

## What was checked

Codex derived the two multiplication rules, the transfer argument, the completion and the Gaussian calculation under Jeffery Kline's direction. Four separate AI contexts received claim statements first, then the proofs. Each searched for failures before checking its assigned argument. The later checks accepted the earlier modules as stated premises. The reports supported the claims with the cell function algebra, size conventions and growth restrictions specified in the manuscript.

A Claude Opus 5.5 review then compared the source packet with He et al. v1 and checked the derivations. It had seen favorable assessments before reading the proofs. It found no defect affecting the main result and checked the optional uncapped polynomial argument only in outline. The assembled proof omits that optional theorem. Two additional readings by Sol checked the transcription against those sources and the new application against the stated premises, respectively.

## Dispositions

| Finding | Disposition |
|---|---|
| E1. The Gaussian moment argument was compressed. | Section 3.4 spells out the multiplicity induction, centering, variance count, Gaussian moment identification and inversion. |
| E2. Entry priors need not be moment determinate. | Sections 4.1 and 5.1 use finite partitions, conditioning on each positive-mass bin, and approximation in mean square. |
| E3. The status of the reference limits was ambiguous. | Theorem 2 asserts existence as a conclusion. Section 5.3 proves it without assuming the iteration succeeds. |
| E4. Extension off spectral support. | Sections 5.3 and 6.2 cover internal gaps and both edges. |
| E5. Zero singular values. | Sections 2 and 6 impose value zero and explain why the convention has no effect on the limit. |
| E6. Risk and positivity. | Theorem 1 uses the explicit expression in (8) of He et al. Uniform integrability suffices for the expectation version. Section 6.5 checks strict positivity separately at finite steps. |

The assembly check identified obsolete working labels, scalar notation and iteration indices. These were corrected. The application check verified the commutator proof, paired Gaussian moment count and sequential limits. The last corollary invokes the external classification in He et al. The reviewers checked the transfer and parameter ranges, without independently proving that classification. The model and sampling conditions for empirical parameter estimation are outside the proof.

## Most useful next independent checks

1. In Section 3.3 derive the normalization exponent with equal output vertices. Try to construct an additional leading overlap using a partial parallel bundle.
2. In Section 4.2 test the interchange of an orthogonal change of letter coordinates with word formation when a letter contains factors depending on the original Gaussian cells.
3. Check the order of approximations in Section 5.3 and the scale change from singular values divided by the square root of the column count to the normalization in He et al.
4. Check that the last corollary uses precisely the conditions of the external deterministic theorem.

None of these checks replaces a full reading. The main proof is entirely analytic. For the reading copy use `make` with pdfLaTeX, including TikZ and the standard AMS packages. Run `make check` on the original files before rebuilding with a different TeX distribution, which may produce different PDF bytes.
