# Release record

**Current verdict: ADMITTED for version 1.0.0.** Version 1.1.0 is a release candidate and is not yet admitted. Version 1.0.0 was admitted 23 December 2026 (Chicago). Jeffery Kline. Admission is a release decision, not peer review or a certificate of correctness. Independent human expert review remains outstanding.

## Version 1.1.0 (release candidate)

24 December 2026. Version 1.1.0 adds a Lean 4 formalization with Mathlib in `lean/` of parts of the proofs. No theorem, proof or other mathematical statement of the paper changed. The author's dated approvals of the new sentences on the formalization (the abstract sentence, the README table and its bullets, the "Formal verification" bullet of *What is new*, the paper's *Formal verification* section and the credit to earlier formalizations) are in [audit/approved-prose-2026-12-24.md](audit/approved-prose-2026-12-24.md).

| Gate | Result | Evidence |
| --- | --- | --- |
| P1 · Prior work and attribution | PARTIAL, as for version 1.0.0. The rescan of 24 December 2026 found no proof or claimed proof of He et al.'s Conjecture 1 (the Semantic Scholar citation search was rate-limited and is logged as not performed). It found three earlier Lean formalizations of nearby material, which the formalization here does not use; the README and the paper now credit them. | [Rescan report](audit/reports/p1-rescan-v1.1.0-2026-12-24.md) |
| A1 · Claims and verification | PASS: the third round of the cold check of every sentence that mentions Lean found no must-fix item; its two should-fix items were resolved ([report](audit/lean-prose-check.md)) | Statement-fidelity audits of the Lean statements at three stages: [R1](audit/lean-fidelity-R1.md), [R2](audit/lean-fidelity-R2.md), [R3](audit/lean-fidelity-R3.md). Cold check of the sentences on Lean: [report](audit/lean-prose-check.md). |
| R1 · Reproduction and archive | pending: tag, archive and DOI. The candidate commit d7d086e passed the strict Lean CI, [run 51570047159](https://github.com/jeff-kline/gaussian-equivalence-matrix-denoising/actions/runs/51570047159): no warnings, no `sorry`, 25 axiom-report lines with only the standard axioms, and a report byte-identical to `evidence/lean-axioms.txt`. Two builds of the paper, also from a clean `git archive` extraction, gave identical PDFs. | `make lean` and the pinned axiom report `evidence/lean-axioms.txt`; see [Verification](VERIFICATION.md). |

## Version 1.0.0

This is the record for version 1.0.0 of *Gaussian equivalence for extensive-rank matrix denoising*. The repository is public at github.com/jeff-kline/gaussian-equivalence-matrix-denoising and controlled by the author. The author's dated approvals of the title, the abstract (also the README introduction) and the About line are in [audit/approved-prose-2026-12-23.md](audit/approved-prose-2026-12-23.md). The release standard is [A Public Standard for This Work](https://jeff-kline.github.io/posts/research-program/index.html).

| Gate | Result | Evidence |
| --- | --- | --- |
| P1 · Prior work and attribution | PARTIAL (searches not performed are listed in the log) | [Search record](audit/P1-SEARCH-LOG.md), Section 8 and Table 1 of the paper. No public proof of He et al.'s Conjecture 1 was found. GitHub code searches for arXiv:2611.29179 returned only paper feeds and a catalogue. The pre-publication rescan of 24 December 2026 (02:47 UTC) found nothing that changes the finding. The Semantic Scholar citations request was rate-limited and is logged as not performed. arXiv was queried through its export API and Zenodo through its record API, the documented client interfaces. |
| A1 · Claims and verification | PASS | [Examinations and checks](audit/exams/README.md): an examination of the source proof modules, an end-to-end examination of the manuscript, and cold claims checks of the abstract, introduction, README, records and Table 1, each with recorded dispositions. The README introduction equals the abstract. |
| R1 · Reproduction and archive | PASS | `make` builds byte-identical PDFs twice, also from a clean `git archive` extraction; the tagged PDF hash is pinned in [VERIFICATION.md](VERIFICATION.md). Tag `v1.0.0` at commit 1645f45341e3718fa783b34011046e55db124d61. Version DOI [10.5281/zenodo.25587258](https://doi.org/10.5281/zenodo.25587258), all versions [10.5281/zenodo.25587257](https://doi.org/10.5281/zenodo.25587257). The Zenodo file `jeff-kline/gaussian-equivalence-matrix-denoising-v1.0.0.zip` (465818 bytes, SHA-256 8decb73f759fd73f45b1262dede4161641c5f0fd6bb2357de93e05297078fbdd, MD5 matching Zenodo's) is byte-identical to the GitHub zipball of the tag, downloaded twice before the release. Zenodo dates the record 24 December 2026 (UTC). Site entry on jeff-kline.github.io. |

The tagged reading copy reads "Release candidate" on its title page and in its running head; the living copy shows the version and the DOI ([corrections and versions](CORRECTIONS.md)).

**Obstacle.** He et al. state the Gaussian equivalence as Conjecture 1 and note that the conditioning arguments for approximate message passing do not apply directly (arXiv:2611.29179, Remark 1). **Reach.** Theorem 2 allows continuous denoisers beyond He et al.'s; no application of it to other denoisers is checked in this release. Corollary 3 combines Theorem 1 with He et al.'s Theorem 1 to transfer their recovery regimes to the actual iterates.

The primary object is a proof. No numerical experiment, computer certificate or formal proof is represented as verification. No independent human specialist has examined the manuscript. Admission concerns the release process and carries no guarantee of correctness, priority or peer review.
