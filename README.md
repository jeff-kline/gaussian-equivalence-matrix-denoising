# Gaussian equivalence for alternating spectral and entrywise denoising

Jeffery Kline

**Status.** Draft for version 1.0.0, 23 December 2026. The source arguments have received AI-assisted review. Independent human expert review remains pending. No tag, archive or DOI has been issued. [Read the paper (PDF)](paper/main.pdf) · [Release record](ADMISSION.md)

An algorithm for matrix denoising alternates between estimating the noise one entry at a time and estimating the signal by shrinking singular values. Both steps reuse the same observed matrix. We prove the Gaussian equivalence conjecture of He, Chen, Ma, Zhang and Yuan for every fixed number of iterations with deterministic state evolution parameters.

The signal is a real rectangular matrix whose law is invariant under left and right orthogonal transformations. The aspect ratio has a positive limit. The empirical distribution of normalized singular values converges in probability, including second moments, to a compactly supported law of positive second moment. The noise is independent of the signal. Its entries are independent and identically distributed with mean zero and finite positive variance. At each step the entrywise estimator sees a scalar Gaussian channel. The spectral estimator has the same limiting input singular value distribution and mean squared error as in an independent Gaussian channel of the predicted variance.

The proof gives the same comparison for continuous denoisers of at most linear growth satisfying centering and orthogonality conditions. It uses a common basis of graphs for entrywise and matrix multiplication.

## What is new

For a positive limiting aspect ratio at most one and positive signal power, the paper proves all three limits of [He et al., Conjecture 1](https://arxiv.org/pdf/2611.29179#page=3). The two distributional limits are in Wasserstein distance of order two. The risk limit is in probability and uses the explicit expression in their equation (8). Identifying a limit of expectations also requires a tail condition.

The general comparison theorem permits changes to both denoisers. Its proof treats two operations on the same random matrix. An entrywise product pairs whole factors at a cell. Matrix multiplication can cancel a matching first factor in reverse order. These two rules let a reader check an iteration by computing scalar projections and Gaussian reference risks. The paper applies the result to a product of two Gaussian matrices with sparse Bernoulli–Gaussian corruption. Under the hypotheses of He et al.'s deterministic recovery criterion, their three regimes carry over to these iterates with dimension taken to infinity before the iteration count.

## Credit and limits

He, Chen, Ma, Zhang and Yuan gave the iteration, the conjecture and the state evolution. Earlier work on graph polynomials, message passing and rotationally invariant estimation is discussed in the introduction and the [search record](audit/P1-SEARCH-LOG.md). Priority remains subject to the limits of those searches.

The theorem concerns fixed depth and deterministic parameters. It gives no guarantee for parameters fitted from the data, for growing depth or for optimality in the non-Gaussian observation model.

## Reading and checking

The [source](paper/main.tex) and all proof sections are included. Run `make` with pdfLaTeX and `make check` for file integrity. [Review record](audit/REVIEW.md) · [Corrections](CORRECTIONS.md) · [License](LICENSE).

AI assisted the derivations, literature search, checking and exposition under the author's direction. Model agreement does not establish correctness. See the review record for the limits of each check.
