Model ID: claude-opus-5-5 · Reasoning effort: max

# Cold examination: Gaussian equivalence for alternating spectral and entrywise denoising

Examined 2026-12-23. Packet: `theorem.md` and the D, W, X, R statement and proof files. `shasum -a 256 -c SHA256SUMS` gave OK for all nine files. Source: He, Chen, Ma, Zhang and Yuan, arXiv:2611.29179v1, read from the arXiv PDF: §§II–III, Appendix A, and Appendix B (Lemma 3 and the MSE identities).

**Independence disclosure.** This run was a subagent started from a session in the author's project workspace, not a fresh session in this folder, so it was not fully isolated. The owner's global instructions and the project memory index were loaded; the index has no entry about this work. The spawn context also contained earlier coordinator messages describing this packet as a candidate solution, giving a provisional assessment, and saying that internal same-model audits had passed. I saw these messages and set them aside. The verdicts below rest only on the nine files and the source paper. I did not open the author's project workspace, ran no Python and did no numerical search.

## Summary

- **The attack failed.** I found no counterexample, no false lemma, and no step that assumes fresh noise or independence across iterations.
- **Statement.** Read as stated, the claim proves Conjecture 1, equations (11)–(13), at every fixed depth. It covers the source's posterior-mean and singular-value-shrinker denoisers with deterministic state-evolution parameters. Its hypotheses are no stronger than the source's own model assumptions. The only addition is a convention for the shrinker at zero, which is asymptotically immaterial. Module X also gives a generalization to continuous maps of at most linear growth that satisfy the channel constraints.
- **Modules.** D, W §§1–3, X and R are VERIFIED at the level of the written arguments, checked by hand below. W §4 is not needed for the main claim and is VERIFIED in outline. Six expository gaps (E1–E6) need expanding before publication. None of them changes a conclusion.
- **Equations (11), (12) and (13):** all three VERIFIED (§4).

## 1. Statement fidelity

| Item | Source | `theorem.md` | Assessment |
|---|---|---|---|
| Model | $Y=L+S$; $m\le n$; $m/n\to\beta\in(0,1]$; $L$ bi-rotationally invariant; $S$ iid with mean 0 and variance $p_s\in(0,\infty)$, independent of $L$ | Same | Match |
| Signal regularity | $\nu_{L,n}\to\nu_L$ weakly a.s. and $\limsup\|L\|_{op}/\sqrt n<\infty$ a.s. | The singular law of $L/\sqrt n$ converges in $W_2$, in probability, to a deterministic compactly supported law with second moment $p>0$ | **Weaker hypothesis.** Weak a.s. convergence plus eventually bounded supports gives a.s. $W_2$ convergence to a compactly supported limit. The source also needs $p_L>0$, since it divides by $p_L$. |
| Iteration | (2)–(3), $L^1=0$, $\tau_L^1=p_L$ | Same, with $h_j=\tau_L^j$, $r_j=\tau_s^j$, $C=(F-aR)/(1-a)$, $a=M(t)/t$; $Y$ reused | Match |
| SE (10) | $\Phi(v)=v\,m(v)/(v-m(v))$ | Same | Match |
| Entrywise denoiser (4)–(5) | Posterior mean at variance $\tau_L^t$ | Same | Match |
| Spectral denoiser (6)–(8) | $\hat f_{\beta,\tau}$ in units $\sigma/\sqrt{np_L}$; $\mu_\tau$ is the limiting law of $L+\sqrt\tau G$ | R uses units $\sigma/\sqrt n$ and $f(s)=\sqrt p\,\hat f(s/\sqrt p)$ | Checked. The Hilbert transforms satisfy $\mathcal H'(s')=\sqrt p\,H(s)$. The source's bracket in (8) is $p$ times R's, so the two risk formulas agree. |
| Extension of the shrinker | App. A: continuous on the positive support; $\hat f(0)=0$ when the support reaches 0; bounded, continuous, nondecreasing on $[0,\infty)$ | Any bounded continuous extension with $f(0)=0$ | **Covers the source's extension when $\beta=1$.** When $\beta<1$ the source leaves $\hat f(0)$ unfixed. Setting it to 0 is a convention: $[f]$ is not well defined at a zero singular value otherwise, and R §1 shows the limiting law has a gap at 0, so the choice does not affect the limits. |
| Defining $m_L$ | (8) defines $m_L$ as a limit of expectations, equated with the explicit right side via [17] | Uses the explicit right side, and notes that uniform integrability of $\lvert L\rvert^2$ is needed for the expectation form | **Faithful reading, correct caveat.** The source's a.s. assumptions do not give uniform integrability. (13) is a statement in probability. |
| Modes of convergence | (11) $W_2$ of the empirical triples; (12) $W_2(\mu_n(R_L^t),\mu_n(R_{\tau_s^t}))$; (13) normalized risk; all in probability | Same; $N$ is a fresh Gaussian independent of $(L,S)$, matching $R_\tau=L+\sqrt\tau G$ | Match |
| Positivity | $\tau_L^t,\tau_s^t>0$ at step $t$ | Positive through the input steps | Equivalent, and in fact automatic: $p>0$ and nondegenerate priors give $0<m(\tau)<\tau$ for $\tau>0$ (Lemma 1 and R §4), so $\Phi(\tau)>0$ at every finite step. |

**Added hypotheses:** only the $f(0)=0$ convention when $\beta<1$. **Dropped:** none of the conjecture's conclusions. **Not claimed:** SURE or other empirical parameters (the source's numerics use them), depth growing with dimension, and the source's Lemma 2 and Theorem 1.

**Verdict on fidelity:** this proves the conjecture as stated. The source's "suitable regularity conditions" become its own model assumptions, in weakened form, plus the zero-value convention. The general continuous-map theorem (X) is a strict extension.

I also checked the packet's scope note. The main claim uses only W's auxiliary transfer on ideal arrays (W §§1–2). Module X cites nothing from W §§3–4, so W's aspect-rate condition is never imposed.

## 2. Attack log (falsification attempts)

**(a) D, the common graph representation.**
- *D2, simplest contraction.* With $B=g$ and $P=g^*$, the product is $GG^\top/n$. Off the diagonal it equals $\sqrt{b_1}M_{gg^*}$ exactly. On the diagonal it is $I+(\sqrt2/n)\sum_u\tilde H_2(g_{xu})$. The error is $O(n^{-1/2})$ in $\|\cdot\|_F/\sqrt n$, and $c=b_j=1$ as claimed.
- *D2 coefficients.* With $B=g$ and $P=g^*g$, the contraction $v=x$ gives $\beta^{-1/2}M_g=(b_1/\sqrt{b_0})M_Q$. With $B=g^*$ and $P=gg^*$, it gives $\beta M_{g^*}=(b_0/\sqrt{b_1})M_Q$. Both match the statement.
- *D1.* For $A=gg^*g$, $X_A\odot X_A=1+\sqrt2X_{A\|A}+O(n^{-1/2})$, using $a(A\|A)=2$. This matches $Z^2=1+\sqrt2\tilde H_2(Z)$. I recomputed the removal coefficient $\sqrt h$ from $a(P)=a(\text{rest})\,a(A)^h h!$.
- *Exponents.* I re-derived both normalization exponents: $n^{h-r}$ per cell in D §2, and $n^{1+h-c}$ in D §3. Leading terms require every shared internal vertex to disappear (D1), or all but one shared vertex to disappear (D2).
- *Bundle letters, no spurious contraction.* Take $B=\{g\text{-edge}\}\|\{A\}$ and $P=g^*$. On the diagonal, $\sum_u g_{xu}^2X_A(x,u)/n$ has mean 0 and variance $O(1/n)$, because $X_A(x,u)$ never uses cell $(x,u)$. This agrees with $\langle B,g\rangle=\mathbb E[g^2Z_A]=0$.
- *Bundle letters, partial pairing.* Pairing $A$ with the whole word $P=A^*$ while $B$'s direct edge survives leaves $u$ and $x\sim y$ in place. Then $h=2$, $c=4$, and the term has order $n^{-1}$.
- *Copy inside a letter.* D1 cannot remove at leading order a copy of $A$ that sits inside a letter of a long factor of $P$. The multiplying $A$ has edges adjacent to the terminal $y$, while the copy's corresponding edges go to an internal join.
- *Leading-term classification.* Every edge of a letter lies on a simple terminal-to-terminal path, so $B\setminus\{x\}$ and $B\setminus\{u\}$ are connected. If $u$ disappears, the whole letter pairs and the surviving shared vertex is $x$. The paired copy has no internal separator, so it is exactly $P$'s first letter. If $u$ survives, nothing else is shared. Coincidence of terminals ($x\sim y$) contributes at leading order only when $Q=\emptyset$, giving $b_jI$.
- *Exactness on the finite span.* This needs the cell family to be an algebra in finite span. It holds for the Hermite-times-polynomial bases of W, which assume all moments and quotient out zero norms; for example, Rademacher noise gives $\operatorname{span}\{1,S\}$. It also holds for X's step-function bases, since refining partitions make the union an algebra of bounded functions. The product expansion at a merged edge is then finite and exact. Its constant term is the Kronecker delta of the two colors, so only equal colors pair.

**(b) Spectral substitution with the same $Y$ reused.**
- *What the matrix calculus sees.* The formal expansion of $[f]\(J_n(\lambda+e))$ uses only creation and contraction among $g$, $e$ and their reversals. The contraction coefficients are $\langle g,g\rangle=1$, $\langle g,e\rangle=0$ and $\langle e,e\rangle=r$, with type-dependent constants. D2 treats bundle letters as atomic (checked in (a)), so the matrix calculus cannot see how $e$'s bundles depend on $g$, on $S$ or on earlier iterates.
- *The isometry.* The map $e\mapsto\sqrt r\,n$, with $n$ the primitive $N$-color, fixes $g$ and every pure-$g$ word. It therefore preserves overlaps with $L$, and it sends the overlap with $E$ to the overlap with $\sqrt rN$.
- *What is used about $e$.* Only two facts: $e\perp\mathcal H$, so $e$ is a letter vector and has no part along a long word; and $\langle e,g\rangle=0$. Both follow from $\mathbb Ee=\mathbb E[ew]=0$ by Gaussian regression inside $\mathcal H$. That regression needs only that $\mathcal H$ is a Gaussian space independent of the cell's own $S$ (D3).
- *No fresh noise is assumed.* At every step the spectral input is $L+E_t$: one letter vector plus the fixed signal. Earlier errors enter only through long factors, which are absorbed into $w_t$, or inside $e_t$'s bundles.
- *Free-probability check.* For $X=cG+E$ with iid cells and $\mathbb E[ge]=0$, $\langle cG,[s^3]\(X)\rangle\to c^2(c^2+r)(1+\beta)$ and $\langle X,[s^3]\(X)\rangle\to(c^2+r)^2(1+\beta)$. The ratio $c^2/(c^2+r)$ is the Gaussian-reference value. Only cell covariances enter, as D2 predicts.
- *Hermite-3 entrywise map at depth 2.* Here $e_1$ contains $\tilde H_3(g)$, $\tilde H_2(g)Z_A$, $g\tilde H_2(Z_A)$, $\tilde H_3(Z_A)$ and terms $a_k(S)\tilde H_k(w)$. The conditional correlation $\mathbb E[ew\mid S]=a_1(S)$ need not vanish; only its mean does. The letter $\ell=a_1(S)g$ has $\langle\ell\otimes\ell^*,g\otimes g^*\rangle=(\mathbb Ea_1)^2=0$, and a direct computation of $\sum_j\ell_{i'j}\ell_{ij}$ against $(GG^\top)_{ii'}$ agrees.

**(c) W's aspect condition.** The rate condition is needed only in W §4. There, unbounded polynomial matrix maps act on actual iterates, and an $O(|m/n-\beta|)$ bias with no rate could be amplified by $n^{\epsilon}$ factors. The main claim never does this. W §2 compares ideal arrays at the actual aspect with a rate, and switching to limiting coefficients costs $o_P(1)$ on arrays of bounded norm. X then uses only operations that are stable in Frobenius norm.

**(d) X, extension to continuous maps.**
- *Spectral maps.* For odd $p$, the dilation argument gives $|[p]\(X)-[p]\(X')|\le\operatorname{Lip}(p)|X-X'|$. This is correct: it is the Lipschitz property of functional calculus in Hilbert–Schmidt norm. Mirsky's inequality gives $W_2\le|\cdot|$ for the normalized singular laws.
- *Entrywise maps.* Only $W_2$ convergence of joint empirical laws is used, with continuous integrands of quadratic growth. A continuous map $u$ need not be Lipschitz.
- *No operator norm.* No operator-norm bound on the actual iterates is used, and X claims none.
- *Orthogonality and centering.* The scalar conditions $\mathbb Ee=\mathbb E[ew]=0$ place $e$ in $\mathcal E$. Zero overlap with the noise in the spectral reference removes the $e$-coefficient from the letter projection. Centering rules out a constant component.

**(e) R, the Gaussian benchmark.** I checked each of the following:
- *Resolvent.*
  - The Gaussian integration-by-parts identity for $\mathbb E_B(\mathcal ZQ)$, and R1 from the first-block trace.
  - The large-$z$ limit of $m^{-1}\operatorname{Tr}(ZQ_{21})=\tau gh$ when $B=0$.
  - The inequality $\int|k_x|^2(1+x^2/|b|^2)\,d\nu\le v/(\eta+\tau\beta v)$.
  - The bilinear Cauchy–Schwarz argument for uniqueness of cluster values.
- *R2 and the risk.*
  - The identity $\langle[q_z]\(R),\sqrt\tau N\rangle=m^{-1}\operatorname{Tr}(ZQ_{21})$.
  - The right side of R2 at $q_z$ equals $\tau[(1-\beta)g/z+\beta g^2]=\tau gh$.
  - $\operatorname{span}\{q_z\}$ is dense.
  - $\int sf\,d\mu=p$ and $M=\tau-\int d^2\,d\mu$.
  - $\int H^2d\mu=\tfrac{\pi^2}{12}\int\rho^3$, via $\int g^3=0$, and $\int H/s\,d\mu=0$.
- *Correction algebra.* In the scalar channel, $r=mh/(h-m)=\Phi_s(h)$. In the spectral channel, $|L-C|^2=Mr/(r-M)=\Phi_L(r)$. $M<r$ follows from $P^2\le(P-M)(P+t)$.
- *Supporting facts.*
  - For any finite-variance prior, the posterior mean is continuous with $|F(y)|\le2|y|+A+\mathbb E|S|/c$.
  - When $\beta<1$, the net bound on the least singular value holds.

**(f) Induction and error propagation.**
- *How errors are carried.* X's notion of realization takes an iterated limit: $k\to\infty$ after $n\to\infty$. It is closed under sums, under continuous entrywise maps of finite tuples with at most linear growth, and under such spectral maps applied to inputs of the form $\lambda+e$. Each step re-establishes that $H_t$ realizes some $w_t\in\mathcal H$ with $\|w_t\|^2=h_t$. No quantitative rate is carried, so errors cannot compound. The depth is fixed, so only finitely many iterated limits occur.
- *Two-atom signal spectrum, $\beta<1$.* In the quantile coupling of X §2, the target quantile $b$ is a step function of the Marchenko–Pastur quantile $a$. Since $a$ has no atoms, odd polynomials approximate $b$ in $L^2$. R §2 gives $\mu_\tau$ a continuous density. Nothing breaks.
- *Rademacher or Bernoulli noise.* Both cell algebras cover it. The posterior mean, $\tanh(y/h)$ for Rademacher noise, is continuous and of at most linear growth.

**Other cases tried, none of which produced a counterexample:**
- coinciding terminals;
- letters nested inside long factors;
- non-Gaussian third moments, which enter only through a cell appearing three times and are therefore subleading;
- correlation with $w$ that depends on $S$;
- zero singular values when $\beta<1$;
- an atom of $\nu$ at 0 (low-rank $L$).

## 3. Verdicts by module and section

"VERIFIED" means I followed the written argument, checked the steps listed in §2, and found it correct. I accepted these standard facts:
- hypercontractivity on product spaces with finite-dimensional local spaces;
- the Lipschitz property of functional calculus in Hilbert–Schmidt norm;
- Marchenko–Pastur;
- Gaussian net bounds;
- Stieltjes inversion.

I did not rebuild every constant in the error estimates.

**D: VERIFIED.**
- §1 Graph structure and counting bound: VERIFIED.
- §2 Entrywise product (D1): VERIFIED.
- §3 Matrix product (D2): VERIFIED.
- §4 Moment bounds, Gaussian limit and operator bound (D3): VERIFIED. The operator-norm bootstrap $x^{2k}\le O_P(\sqrt n)+O_P(1)\sum_{j<2k}x^j$ is correct.
- E1 (expository): §4 compresses the joint Gaussian limit of the long factors into "D1 is the Hermite recurrence". It needs a short paragraph on the induction over total degree, on why nonempty scalar graphs are centered, and on the $O(n^{-2})$ variance of empirical averages.

**W: VERIFIED for everything the main claim uses.**
- §1 Two descriptions of the same arrays: VERIFIED for the polynomial-moment statements.
- E2 (expository): the paragraph on weak convergence when $S$ has indeterminate moments is compressed. The main claim does not need it, because X §1 puts bin indicators of $S$ into the cell algebra.
- §2 Spectral transfer: VERIFIED. This includes the isometry intertwining, the moment identity $\langle X,[s^{2k-1}]\(X)\rangle/(mn)$ and compact support.
- §3 Induction and orthogonality on the ideal calculus: VERIFIED.
- §4 Actual uncapped compositions: VERIFIED in outline. Paley–Zygmund with hypercontractivity and exchangeability transfers the rate to the maximum entry. This section requires the stated aspect rate and is not used by the main claim.

**X: VERIFIED.**
- §1 Realizations of the completed space: VERIFIED.
- E3 (expository): the X statement lists "the reference limits … exist and are deterministic" among its hypotheses, but §3 proves this. It should be reworded as a conclusion.
- §2 Realizing the signal by the quantile coupling: VERIFIED. The coupling $L\overset{d}{=}U_G\Sigma_LV_G^\top$ is exact by uniqueness of the invariant law on an orbit, and $G$ is only auxiliary.
- §3 Spectral transfer on the completion: VERIFIED.
- §4 Closing the recursion: VERIFIED.

**R: VERIFIED.**
- §1 Reference resolvent: VERIFIED.
- §2 Boundary values: VERIFIED. This reproves known regularity of the information-plus-noise law (continuous density, a gap at 0 when $\beta<1$); I checked the key inequality and the uniqueness argument.
- E4 (expository): say explicitly that $f$ may be extended across internal gaps of the support, toward 0, and beyond the top edge by any continuous bounded choice, and that the choice does not affect the limits.
- §3 Reference orthogonality and risk: VERIFIED.
- §4 Substitution in He et al.: VERIFIED.
- E5 (expository): add one sentence on the $f(0)=0$ convention for $\beta<1$ relative to the source's nondecreasing extension.

**`theorem.md`: VERIFIED** as a corollary of X and R.
- E6 (expository): say in the main claim, not only in the remark, that $m_L$ means the explicit right side of (8), and that uniform integrability is needed only for the expectation form. Also note that positivity of the variances is automatic at finite depth.

**FALSE findings: none. Gaps that affect correctness: none found.**

## 4. Equations (11), (12) and (13)

- **(11): VERIFIED.** $H_j$ realizes $w_j\in\mathcal H$ with $\|w_j\|^2=h_j$. Hence the joint empirical law of $(S,H_j)$ converges in $W_2$ to that of $(s,\sqrt{h_j}z)$ with $z$ independent of $s$. The corrected map $C_{s,h_j}$ is continuous with linear growth, so the triple $(S,R_s^j,S^j)$ converges as claimed.
- **(12): VERIFIED.** X §3 uses W on ideal inputs, Mirsky's inequality and the completion. It shows that $\mu_n(R_L^j)$ and $\mu_n(L+\sqrt{r_j}N)$ both converge in $W_2$ to the same deterministic compactly supported law. The triangle inequality then gives (12).
- **(13): VERIFIED.** The raw shrinker, extended to be bounded and continuous with $f(0)=0$, is an admissible test in X §3. So $|L-F_{L,r_j}(R_L^j)|^2$ has the same limit as in the Gaussian reference. R §3 identifies that limit with the right side of (8) at $\tau=r_j=\tau_s^j$.

## 5. Residual risk

- **Limits of this check.** This verification is by reading and by the hand checks in §2; it is not a formal proof check. The most delicate points are the leading-term classification in D2 for bundle letters and the matching of the scalar and matrix descriptions in W §1. A written-out case analysis of D §§2–3 would most improve confidence.
- **Independence.** This examiner is also a Claude model and, as disclosed above, did not run in a fully isolated session. A reader from another model family, or a human specialist in random matrices, working on D §§2–3 and W §2 would add genuinely independent coverage.
