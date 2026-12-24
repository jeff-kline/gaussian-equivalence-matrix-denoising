# Gaussian equivalence for extensive-rank matrix denoising

Jeffery Kline

**Status.** Draft for version 1.0.0, 23 December 2026. The source arguments have received AI-assisted review. Independent human expert review remains pending. No tag, archive or DOI has been issued. [Read the paper (PDF)](paper/main.pdf) · [Release record](ADMISSION.md)

He, Chen, Ma, Zhang and Yuan proposed an algorithm that estimates a signal matrix of rank proportional to its dimension from additive noise with independent, non-Gaussian entries. It alternates an entrywise estimate of the noise with a spectral estimate of the signal, and both steps reuse the same observation. They conjectured that each step behaves as if it saw Gaussian noise of a predicted variance. We prove their conjecture at every fixed iteration. The entrywise noise estimate asymptotically behaves as in a scalar Gaussian channel. The input to the spectral step has the singular value distribution of the signal plus independent Gaussian noise of the predicted variance, and the spectral estimate has the corresponding mean squared error. As in the conjecture, the signal's law is invariant under left and right orthogonal transformations. Beyond that, we assume only that its normalized singular value distribution converges in probability, with second moments, to a compactly supported law of positive second moment, and that the noise entries have mean zero and finite positive variance.

The proof gives a general comparison theorem. Any alternation of continuous entrywise and spectral denoisers of at most linear growth obeys the same Gaussian predictions, provided a centering condition and two orthogonality conditions hold in the Gaussian reference channels. These conditions involve only scalar and spectral calculations, so the theorem gives a way to analyze other algorithms of this kind. The key step is one graph expansion for entrywise and matrix products. It shows that the dependence built up by reusing the same observation can be replaced by an independent Gaussian matrix when computing spectral statistics.

As a consequence, for the Gaussian-product model of robust principal component analysis, the three recovery regimes and the noise threshold that He et al. identified through their state evolution describe the actual iterates, with the dimension growing before the number of iterations. Throughout, the tuning parameters are deterministic.

## What is new

For a positive limiting aspect ratio at most one and positive signal power, the paper proves all three limits of [He et al., Conjecture 1](https://arxiv.org/pdf/2611.29179#page=3). The two distributional limits are in Wasserstein distance of order two. The risk limit is in probability and uses the explicit expression in their equation (8). Identifying a limit of expectations also requires a tail condition.

The general comparison theorem permits changes to both denoisers. Its proof treats two operations on the same random matrix. An entrywise product pairs whole factors at a cell. Matrix multiplication can cancel a matching first factor in reverse order. These two rules let a reader check an iteration by computing scalar projections and Gaussian reference risks. The paper applies the result to a product of two Gaussian matrices with sparse Bernoulli–Gaussian corruption. Under the hypotheses of He et al.'s deterministic recovery criterion, their three regimes carry over to these iterates with dimension taken to infinity before the iteration count.

## Credit and limits

He, Chen, Ma, Zhang and Yuan gave the iteration, the conjecture and the state evolution. Earlier work on graph polynomials, message passing and rotationally invariant estimation is discussed in the introduction and the [search record](audit/P1-SEARCH-LOG.md). Priority remains subject to the limits of those searches.

The theorem concerns fixed depth and deterministic parameters. It gives no guarantee for parameters fitted from the data, for growing depth or for optimality in the non-Gaussian observation model.

## Reading and checking

The [source](paper/main.tex) and all proof sections are included. Run `make` with pdfLaTeX and `make check` for file integrity. [Review record](audit/REVIEW.md) · [Corrections](CORRECTIONS.md) · [License](LICENSE).

AI assisted the derivations, literature search, checking and exposition under the author's direction. Model agreement does not establish correctness. See the review record for the limits of each check.
