# P1 prior-art rescan for v1.1.0 (Lean formalization), 24 December 2026 UTC

Baseline: `audit/P1-SEARCH-LOG.md` of the release (last rescan 2026-12-24 02:47 UTC). All times below are 2026-12-24 UTC.

## Verdict

- **Theorems:** no proof or claimed proof of He et al. Conjecture 1 was located in the searches below. Nothing found bears on the theorems.
- **Credit for v1.1.0:** no earlier Lean formalization of the letter/word structure theorems, the overlap classification or the correction algebra was located. Earlier Lean work on adjacent material exists, and I recommend a short related-formalizations sentence (not a dependency credit; a grep of the `lean` branch found no "formal-papers"/"adapted from"/"based on" text, and I saw no sign of reuse):
  1. **Posterior-mean continuity.** TauCeti, `TauCeti/Probability/ScoreBasedDiffusion/Denoiser/Continuity.lean`, `continuousOn_denoiser`: joint continuity of the posterior mean under a finite first moment (commit fc1305c48, 2026-12-19). This overlaps the continuity half of our `posteriorMean_regular` (P1). I saw no linear-growth bound in that file. https://github.com/TauCetiProject/TauCeti
  2. **Jones–Pesenti (cited in the paper) is formalized in Lean:** google-deepmind/formal-papers-2024, `arxiv/2404.07881/` (diagram basis, two-root cavity diagrams, `GFOMStateEvolution.lean`, BP–AMP equivalence). README says complete and `sorry`-free (not compiled by me). Latest commit seen for that directory 2026-12-20; an earlier one 2026-12-04. Vector iterations with a Wigner matrix; a text grep of the two Cavity* files I downloaded found no series-parallel or overlap material.
  3. **Two-terminal series/parallel composition:** google-deepmind/formal-papers, `PaperLib/Combinatorics/Graph/TwoTerminalComposition.lean` (multigraphs, `seriesComp`, `parallelComp`, from arXiv:2107.13333; commit 2026-12-04). The `lean` branch's `TwoTerminal.lean` defines the same two operations on simple graphs. Definitions only overlap; no decomposition-uniqueness result was seen there.
- **Optional / lower relevance:** hendrydong/FormalizeSampling `Identities/Tweedie.lean` (repo created 2026-10-21; defines `posteriorMean`, proves measurability and smoothed-density continuity; no posterior-mean continuity or growth lemma among the theorem names matched). LeanPool KLS `Posterior/JointRegularity.lean` (smoothness of posterior means in a different setting). formal-papers `PaperLib/Order/PartialOrder/SeriesParallel/Decomposition.lean` (unique ordinal-sum decomposition for posets; an analogue of unique word factorization, not the same statement). formal-papers `Statistics/Bayesian/{TiltedChannel,MismatchedGaussianChannel}.lean` (scalar Gaussian channel posterior mean, Tweedie identity; headers read, no continuity/growth statement seen there).

Limits: Lean files were screened by headers, declaration names and greps, not read in full or compiled. "Not located" is bounded by these searches.

## Searches

### Conjecture 1 (forward scan)

| Time | Query / URL | Result |
|---|---|---|
| 05:52 | `gh search repos` (limit 100): `2611.29179`; `Gaussian equivalence denoising`; `Gaussian equivalence OAMP`; `He Chen Ma Zhang Yuan`; `extensive-rank denoising` | each 0 |
| 05:53 | `gh search code "2611.29179"` | 17 files: Open Lemma entry, daily arXiv feeds/digests, unrelated numeric data. No proof file seen by name (contents of feeds not reopened) |
| 05:53 | `gh search code`: `"Gaussian equivalence" denoising OAMP`; `"Gaussian equivalence" OAMP`; `"He Chen Ma Zhang Yuan"`; `"extensive-rank" denoising` (quoted as passed to gh) | each 0 |
| 05:53 | arXiv API `abs:"matrix denoising"`, newest first (47 total, 25 listed) | newest entries: 2612.01603 (Generalized PCA and its consistency), then the source, then 2610.07284 (empirical-Bayes spectral pooling); by title only the source is on this problem |
| 05:53 | arXiv API `abs:"Gaussian equivalence" AND (abs:denoising OR abs:"message passing")` | 4; only the source is on this problem |
| 05:53 | arXiv API `abs:"state evolution" AND (abs:"robust PCA" OR abs:OAMP OR abs:"matrix denoising")` | 21; newest after source is 2608.11828 (older) |
| 05:54 | arXiv API `abs:"extensive-rank" OR ti:"extensive rank"` | 20; nothing newer than the source |
| 05:54 | https://export.arxiv.org/abs/2611.29179 | v1 only |
| 05:54 | https://hexagonmath.org/robots.txt | `/search`, `/api/query` disallowed; not used |
| 05:54 | https://hexagonmath.org/rss/all | 50 items, 03:08–05:53; keyword screen of titles/descriptions: only two tensor-rank false positives |
| 05:54–05:55 | https://hexagonmath.org/list/2612?page=1..29 | all HTTP 200; 6820 distinct ids, 2612.00001–2612.07014. Keyword screen (denois, message passing, AMP, state evolution, Gaussian equivalence, robust PCA, extensive rank, series-parallel, cactus, Onsager, rotational invariance, spiked, shrinkage, singular value, matrix recovery): 8 hits, all unrelated by title (includes 2612.06838 on chromatic roots of series-parallel graphs) |
| 05:54 | aiXiv `/api/v1/papers?q=` `2611.29179`; `extensive-rank matrix denoising`; `OAMP`; `Gaussian equivalence denoising` | each count 0 |
| 05:54 | OpenAlex `works?filter=cites:W7239414933` (curl) | NOT PERFORMED (HTTP 429) |
| 06:06 | Same URL via WebFetch | count 0 |
| 05:54, 05:56, 06:07 | Semantic Scholar `paper/arXiv:2611.29179/citations` | NOT PERFORMED (HTTP 429, three times) |
| 05:56 | OpenCitations `index/v2/citations/doi:10.48550/arxiv.2611.29179` | `[]` |
| 05:56 | DataCite `dois/10.48550/arxiv.2611.29179` | citationCount 0 |
| 05:54 | Open Lemma `catalog/papers/2611/2611.29179.json` (raw.githubusercontent) | problem 2611.29179-01 status `open`, formal `none`, novelty `unchecked` |
| 06:06 | WebSearch: `"Gaussian equivalence" conjecture proof extensive-rank matrix denoising OAMP non-Gaussian noise 2611.29179` | no proof among returned links |
| 06:00–06:06 | `gh search code` in google-deepmind formal-papers, formal-papers-2021..2026, formal-conjectures: `2611.29179`, `matrix denoising`, `Gaussian equivalence` | identifier: 0 in all; matrix denoising: 0 in all; Gaussian equivalence: keyword matches in unrelated files (main: SubGamma, HilbertCosh; others: e.g. 2112.08985, 2204.06265, 2403.02051, 2604.17578, 2609.34613, 2610.07404, 2611.21944, none on this problem by path/README line). |

### Lean formalizations

| Time | Query | Result |
|---|---|---|
| 05:56–06:00 | First batch of `gh search code/repos` | NOT PERFORMED (my script quoting error and TLS timeouts); stopped and rerun |
| 06:00–06:03 | `gh search code --language lean` (limit 50): `series-parallel`; `SeriesParallel`; `two-terminal` | 50/50/42 hits: formal-papers(-2021, -2023), apnelson1/Matroid (matroids), caiusdfolkerts/research (name only: unimodular series-parallel), others; relevant ones above |
| 06:01 | same: `approximate message passing`; `approximateMessagePassing` | 2 files (formal-papers-2024, 2404.07881); 0 |
| 06:01–06:03 | same: `Onsager`; `state evolution`; `tree diagram`; `cactus matrix` | Ising/quantum/Dynkin/reliability-type hits by path, plus formal-papers-2024 2404.07881; shown top 20 of each only |
| 06:02 | same: `posterior mean denoiser`; `posteriorMean`; `Tweedie` | 3 / 50 / 50; TauCeti, FormalizeSampling, LeanPool, formal-papers as above (top 20 screened) |
| 06:02 | same: `Wick test graph` | 0 |
| 06:02–06:03 | `gh search repos`: `series-parallel Lean` | 1: iyalice/Series-Parallel_lean (file names indicate analytic asymptotics; not examined further) |
| 06:02–06:03 | `gh search repos`: `approximate message passing Lean`; `AMP state evolution formalization`; `message passing Lean formalization`; `posterior mean Lean`; `traffic free probability Lean` | each 0 |
| 06:00 | formal-papers recursive tree | truncated by GitHub (54,042 lines); filename grep therefore partial |
| 06:00 | formal-papers code search: `series-parallel`, `message passing`, `posterior mean`, `state evolution` | files listed above read at header level; `message passing` hits are factor graphs/belief propagation and random graphs (by path) |
| 06:06 | `gh search repos` `2404.07881`; `2604.11729`; `series-parallel` | 0; 0; 15 unrelated software/hardware repos, no Lean |
| 06:07 | `gh search code` `2604.11729`; `self-avoiding cumulant`; `linear growth posterior mean` | notes/digests only (incl. rom1504/math notes, not opened), no Lean; 0; 0 |
| 06:07 | `gh search code --language lean`: `series_parallel unique decomposition`; `seriesComp parallelComp` | no output |
| 06:06 | WebSearch: `Lean 4 formalization approximate message passing state evolution diagrams series-parallel graphs` | no Lean work among returned links |

## Note by the coordinator (24 December 2026)

TauCeti commit fc1305c48 has author date 2026-12-18T20:56:15Z and commit date 2026-12-19T04:46:08Z (GitHub API, checked 24 December 2026). Both fall on 18 December 2026 in Chicago time, which the release records use; the README says "committed 18 December 2026".
