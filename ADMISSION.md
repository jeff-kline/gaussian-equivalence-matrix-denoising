# Release record

**Current verdict: DRAFT, not yet admitted.** Jeffery Kline, proposed version 1.0.0, 23 December 2026. The repository is a private GitHub repository controlled by the author (github.com/jeff-kline/gaussian-equivalence-matrix-denoising), to be made public before the tag; no tag, archive or DOI has been issued. The release standard is [A Public Standard for This Work](https://jeff-kline.github.io/posts/research-program/index.html).

| Gate | Status | Evidence and next check |
|---|---|---|
| P1. Prior work | PARTIAL | [Search record](audit/P1-SEARCH-LOG.md), Section 8 and Table 1 of the paper. GitHub code searches for arXiv:2611.29179 on 23 December 2026 returned only paper feeds and a catalogue; none of the logged GitHub searches found a proof. The pre-publication rescan of 24 December 2026 (02:47 UTC) found nothing that changes the finding; repeat it if the tag is more than 7 days later. |
| A1. Claims and evidence | PARTIAL | [Examinations and checks](audit/exams/README.md). The author approved the title on 23 December 2026 and the current abstract later the same day, replacing an earlier approved version. A final cold claims check covered the README and records; the new abstract has its own cold check. |
| R1. Release and stewardship | PARTIAL | Local TeX, PDF, license, citation metadata, build instructions and correction policy. No public repository, tag, archive, verified DOI or site entry. |

**Obstacle.** He et al. state the Gaussian equivalence as Conjecture 1 and note that the conditioning arguments for approximate message passing do not apply directly (arXiv:2611.29179, Remark 1). **Reach.** Theorem 2 allows continuous denoisers beyond He et al.'s; no application of it to other denoisers is checked in this release. Corollary 3 combines Theorem 1 with He et al.'s Theorem 1 to transfer their recovery regimes to the actual iterates.

The primary object is a proof. No numerical experiment, computer certificate or formal proof is represented as verification. No independent human specialist has examined the manuscript. Admission concerns the release process and carries no guarantee of correctness, priority or peer review.
