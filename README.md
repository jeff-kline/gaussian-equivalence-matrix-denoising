# Gaussian equivalence for extensive-rank matrix denoising

Jeffery Kline

**Status: version 1.0.0 admitted 2026-12-23.** Tag [`v1.0.0`](https://github.com/jeff-kline/gaussian-equivalence-matrix-denoising/releases/tag/v1.0.0), version DOI [10.5281/zenodo.25587258](https://doi.org/10.5281/zenodo.25587258), all versions [10.5281/zenodo.25587257](https://doi.org/10.5281/zenodo.25587257). The archive has been verified. The proofs passed process-separated AI reviews; admission is a release decision, not peer review, and independent expert review is pending. [Read the paper (PDF)](paper/main.pdf) · [Release record](ADMISSION.md)

Iterative algorithms that estimate a matrix from noisy data are often analyzed by assuming that, at every step, the remaining noise is Gaussian and independent of the quantity being estimated. [He, Chen, Ma, Zhang and Yuan](https://arxiv.org/abs/2611.29179) conjectured that this prediction is exact in the limit for their algorithm for denoising a signal matrix of rank proportional to its dimension, even though the noise entries need not be Gaussian and every step reuses the same observation. We prove their conjecture. At every fixed iteration, and with deterministic tuning parameters, each step of the algorithm behaves as if it saw independent Gaussian noise of the variance predicted by their state evolution: the entrywise step acts as a scalar Gaussian channel, the input of the spectral step has the singular value distribution of the signal plus independent Gaussian noise, and the spectral estimate attains the predicted mean squared error. As in the conjecture, the signal's law is invariant under left and right orthogonal transformations. Beyond that, we assume only that the signal and the noise are independent and the two dimensions grow proportionally, that the signal's normalized singular value distribution converges in probability, with second moments, to a compactly supported law of positive second moment, and that the noise entries are independent and identically distributed with mean zero and finite positive variance.

The proof gives a general comparison theorem: any alternation of continuous entrywise and spectral denoisers of at most linear growth, with the spectral ones vanishing at zero, obeys the same Gaussian predictions at every step whose predicted variances are positive, provided three conditions hold that involve only scalar and spectral Gaussian calculations. Its key step is a graph expansion showing that, in spectral statistics, the dependence created by reusing the observation can be replaced by an independent Gaussian matrix. As a consequence, for robust principal component analysis with a Gaussian-product signal and Bernoulli–Gaussian noise, and under the hypotheses of He et al.'s theorem, the recovery regimes and noise-to-signal threshold that they derived from their state evolution hold for the actual iterates, with the dimension growing before the number of iterations.

## What is new

He, Chen, Ma, Zhang and Yuan ([arXiv:2611.29179](https://arxiv.org/abs/2611.29179)) studied an alternation of entrywise and spectral denoising for direct observations, a construction that He, Ma and Yuan had developed for compressive robust PCA. They analyzed it by a state evolution and stated as their Conjecture 1 that each step behaves as in an independent Gaussian channel. They noted that the conditioning arguments behind state evolution for approximate message passing do not apply directly. Diagram expansions of iterative algorithms, due to Jones and Pesenti and to Gorini, Jones, Kunisky and Pesenti, give Gaussian limits for first-order methods whose state is a vector.

The paper contributes the following.

- **He et al.'s conjecture (principal result, Theorem 1).** Let $m\le n$ with $m/n\to\beta\in(0,1]$. For their recursion with deterministic parameters, at every fixed iteration, in probability: the joint empirical law of the noise, the entrywise input and the corrected entrywise estimate converges in $W_2$ to that of a scalar Gaussian channel; the singular value distribution of the spectral input converges in $W_2$ to that of the signal plus independent Gaussian noise of the predicted variance; and the spectral estimate's normalized squared error converges to the risk in He et al.'s equation (8). The signal is bi-orthogonally invariant, with normalized singular value law converging in probability, with second moments, to a compactly supported law of positive second moment. The noise is independent of the signal and has i.i.d. entries with mean zero and finite positive variance.
- **A comparison theorem (Theorem 2).** The same three comparisons hold for alternations of continuous entrywise and spectral maps of at most linear growth, provided the spectral maps vanish at zero and a centering condition and two orthogonality conditions hold in the Gaussian reference channels. The comparisons hold at each fixed step whose input variances are positive. No operator-norm bound on the iterates is assumed.
- **Robust PCA (Corollary 3).** For the Gaussian-product signal with Bernoulli–Gaussian noise, with rank and sparsity fractions $0<\gamma,\rho<1$, deterministic parameters, and under the hypotheses of He et al.'s Theorem 1 (which exclude $D=1$ when $\Delta_s>0$), the three recovery regimes and the noise-to-signal threshold that He et al. derived from their state evolution hold for the actual iterates, with the dimension growing before the number of iterations.
- **The tool (Theorem 4).** Two multiplication rules for one graph basis of rectangular arrays: entrywise products of long paths follow the Hermite recurrence, and a matrix product by a letter (a single edge or a bundle of parallel paths) extends a path and cancels only an exactly reversed first letter. Section 4 works the first feedback cycle of a cubic iteration in this language.

The following are not new.

- The iteration, its state evolution, the recovery regimes and the threshold formula are He et al.'s. The spectral shrinker and its risk come from Troiani et al.; Section 6 derives the risk directly without any optimality property.
- The argument belongs to the diagram method of Jones and Pesenti and of Gorini, Jones, Kunisky and Pesenti. Rule (i) of Theorem 4 parallels Jones and Pesenti's Hermite description of tree diagrams (their Theorem 4.11), and rule (ii) for single edges parallels the walk expansion in the proof of Gorini, Jones, Kunisky and Pesenti's Lemma 6.23; their Proposition 6.26 produces matrices of two parallel walks, but from entrywise products of vectors. For approximate message passing, Wang, Zhong and Fan's Lemma 2.12 reduces Lipschitz maps to tensor-network comparisons under an operator-norm bound. What we did not find in those papers is the matrix rule for bundles of parallel paths, the replacement of one noise direction by an independent Gaussian matrix in spectral calculations, and the mean-square completion to continuous maps.

These statements are bounded by the sources we searched. Table 1 of the paper compares the closest results we found; the [prior-work record](audit/P1-SEARCH-LOG.md) lists the searches.

## Earlier work

Universality of state evolution for approximate message passing is known for structured and independent-entry matrices (Dudeja, Lu and Sen; Wang, Zhong and Fan; Lovig, Wang and Fan, the last with spectral maps), and for rank-one quadratic sensing with a matrix state (Nguyen, Lu and Sen). In the approximate message passing settings the random matrix multiplies the iterate; here the noise is added to the signal and enters every step inside the entrywise and singular value maps. Speicher and Wendel prove a Gaussian equivalence for a single entrywise polynomial step applied to orthogonally invariant matrices. The full credit, with section and theorem numbers, is in Sections 1 and 8 of the paper.

## Paper

[Read the paper](paper/main.pdf) or [inspect the TeX source](paper/main.tex). Build it with `make`.

- Section 1 states the results and the difficulty, and Section 2 states Theorems 1 and 2 and Corollary 3.
- Section 3 proves the multiplication rules (Theorem 4), and Section 4 works through the first feedback cycle.
- Section 5 proves Theorem 2, and Section 6 computes the Gaussian reference channels and proves Theorem 1.
- Section 7 proves Corollary 3, and Section 8 compares related work and lists open questions.

No result depends on a numerical computation, and there is no formalization. The proofs were checked by process-separated AI reviews; independent human expert review is pending. See the [release record](ADMISSION.md).

Jeffery Kline directed the work and used AI in deriving, checking and writing it.

## Citation

Jeffery Kline, *Gaussian equivalence for extensive-rank matrix denoising*, version 1.0.0, [doi:10.5281/zenodo.25587258](https://doi.org/10.5281/zenodo.25587258). All versions: [doi:10.5281/zenodo.25587257](https://doi.org/10.5281/zenodo.25587257). See the [citation metadata](CITATION.cff) and [correction policy](CORRECTIONS.md).

## License

The paper and its source are available under GPL-3.0-only. [License](LICENSE) · [Citation metadata](CITATION.cff) · [Corrections and versions](CORRECTIONS.md)
