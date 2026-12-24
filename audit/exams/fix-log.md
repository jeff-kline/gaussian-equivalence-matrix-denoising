Model: claude-opus-5-5 · reasoning effort: max

# Fix log: exam-main.md and claims-check.md applied to paper/main.tex (base 18a7e72)

Only `paper/main.tex` and `paper/main.pdf` were changed. Nothing was committed or pushed. The title, the abstract and the Role of AI section are byte-identical to 18a7e72: md5 of each block matches `git show 18a7e72:paper/main.tex`. The running head is still "Draft".

**Build.** `make` runs three pdflatex passes. An independent three-pass build in scratch produced a byte-identical PDF. Its main.log has 0 errors, 0 "undefined", 0 Overfull, 0 Underfull and 0 Warning lines. `pdffonts` lists 16 fonts, all Type 1, with no Type 3. **The paper has 23 pages, the same as 18a7e72.**

**Theorem statements.** I diffed every theorem, corollary, lemma and proposition environment against 18a7e72. The only change is Theorem 2's "admissible" (C3d). No mathematical content changed.

## Exam items (exam-main.md)

| Item | Disposition | New text / reason |
|---|---|---|
| A1a | no action (VERIFIED) | |
| A1b | APPLIED | "Each term is centered and orthogonal to $w$, so … $\mathbb Ee=\mathbb E(ew)=0$ for every $\theta$, which is condition 1 of Section 2.3. The terms are also mutually orthogonal, which gives (4)." |
| A1c | no action (VERIFIED) | The $e_1$ display was rewritten in $\mathrm{He}_k$ notation (A1l(ii)). The coefficients are unchanged: $3\theta_1c^2\mathrm{He}_2=3\sqrt2\theta_1c^2h_2$ and $\theta_1c^3\mathrm{He}_3=\sqrt6\theta_1c^3h_3$. |
| A1d | no action (VERIFIED) | Only the rename $x\to\xi$ (A1l(iii)). |
| A1e | no action (VERIFIED) | Same content, clearer wording: "where $\mu$ is the singular law of $R/\sqrt n$ and its moments $\int x^{2k}d\mu$ for $k=1,2,3$ are the Marchenko–Pastur values …". |
| A1f | APPLIED | "Condition 2 forces the coefficient of $x$ in $v_1$ to remove the length-one part of (5), which is proportional to $\xi=cg+e_1$; in particular it removes the component along the noise letter (Section 5.1)." |
| A1g | no action (VERIFIED) | |
| A1h | APPLIED-MODIFIED | "…and through products of $g$ and $\mathrm{He}_2(g)$ with Hermite polynomials of long factors." A1h's own expansion also contains the term $\mathrm{He}_2(g)Z$ (from $\mathrm{He}_3(\hat w)$) and $g\,\mathrm{He}_2(Z)$, so "products of $g$ with long factors" alone would be incomplete. |
| A1i | no action (VERIFIED) | |
| A1j | no action (VERIFIED) | |
| A1k | APPLIED | "Let $X_2=J_n(cg+e_2)$ be the ideal spectral input. … Hence the spectral statistics of the ideal input $X_2$ match those of $cG+\sqrt{r_2}N$ (Section 5.1). Theorem 2 asserts the same for the actual iterates when the maps are in its class." |
| A1l(i) | APPLIED | "In products of $X_2/\sqrt n$ and its transpose …"; $X_2$ is defined in the preceding sentence. |
| A1l(ii) | APPLIED-MODIFIED | Section 4 uses $\mathrm{He}_k$, which it already used for $e_2$, rather than a new symbol: "the functions $s^a\mathrm{He}_k(g)/\sqrt{k!}$ … $\mathrm{He}_k$ the probabilists' Hermite polynomials"; colors "$s\,\mathrm{He}_2(g)/\sqrt2$ and $\mathrm{He}_3(g)/\sqrt6$". I made the same change in the §3.2 rule-(i) example, where $h_2$ stood next to the multiplicity $h=1$: "$Z^2=1+\sqrt2\,\mathrm{He}_2(Z)/\sqrt2$ … where $\mathrm{He}_2(x)=x^2-1$ and $\mathrm{He}_2(Z)/\sqrt2$ has unit norm." |
| A1l(iii) | APPLIED-MODIFIED | The spectral variable is now $x$: "Write $x$ for the variable of a spectral function, as in Section 2.2"; $[x^3]\(X_1)$; $v_1(x)=x^3-(1+\beta)\tau x$; also §5.1's $[x^{2k-1}]$. To free $x$, the letter vector of §4 is renamed $\xi$ ($\xi=cg+e_1$, $\xi\xi^*\xi$, $M_\xi$, $w_2=cg-\sqrt\beta\,\xi\xi^*\xi$). Section 6 keeps $s$ as its spectral variable; §6.4 redefines $s$ explicitly and neither report flagged it. |
| A1l(iv) | APPLIED | "The calculation uses Theorem 4 and Section 3.3, together with the spectral transfer of Section 5.1 and the Gaussian regression of Section 5.2, which the general proof establishes." |
| A2a–A2c | no action (VERIFIED) | |
| A2d | APPLIED | §3.2: "a letter always extends the word, and when the word begins with the letter's exact reverse it also cancels that first letter." §1: "The letter always extends the path, and when the path begins with the letter's exact reverse it also cancels that first letter; no single branch of a bundle cancels at leading order." |
| A2e | APPLIED-MODIFIED | §1: "In a matrix product a path is multiplied by a letter, which is a single edge or a bundle of parallel paths. … reaches a spectral step either inside letters, which matrix products treat as indivisible, or inside long paths …". The definition of a letter moved to the preceding sentence instead of a parenthesis. |
| A3a–A3c | no action (VERIFIED) | |
| A3d(1) | APPLIED | After Corollary 3: "Part (b) relies on [He, Theorem 1]. Three of its hypotheses hold automatically: $\beta\in(0,1]$ (Section 2.1), $0<d_L<1$ and $0\le d_s<1$, for the values $d_s=\rho$ and $d_L=\gamma(1+\beta-\beta\gamma)$ recalled in Section 7.3, since $1-d_L=(1-\gamma)(1-\beta\gamma)$. What remains are the standing assumptions of [He, Lemmas 1 and 2] for these priors and the exclusion of $D=1$ when $\Delta_s>0$." §7.3: "For $0<\gamma<1$ the equation $D=1$ holds only on the curve $\gamma=\gamma_{\rm loc}(\rho;\beta)$, because its other root in $\gamma$ is at least $(1+\beta)/(2\beta)\ge1$. So when $\Delta_s>0$ the hypothesis $D\ne1$ of Corollary 3(b) removes exactly this curve." The hypothesis forms match He's Theorem 1 in the v1 source (l.426–431). The root claim was checked by hand. The corollary statement is unchanged, and the conditional on $\Delta_s>0$ is kept. |
| A3d(2) | APPLIED | "All results are proved at a fixed number of iterations, and Corollary 3(b) then lets that number grow after the dimension. Throughout, the tuning parameters are deterministic, …" |
| A4a | no action (VERIFIED) | The SW sentence and "first-order state" changed under cc5 and cc15. |
| A4b | APPLIED | New column "How the random matrix enters". JP: "multiplies the vector state (Def. 4.13)". GJKP: "(Sec. 1)". DLS: "multiplies the vector iterate (eq. (2))". WZF: "(eq. (2.1))". SW: "argument of one entrywise map". He: "added to the signal; inside the entrywise and singular value maps at every step". This paper: "as in He et al.". New NLS row: "sensing operator on the matrix iterate, its adjoint on the residual (eq. (11)) / centered rank-one sensing matrices, compared with GOE (Sec. 2.1) / $d\times d$ matrix / spectral maps in $C_b^4$ (Assump. 2.1) / yes / observables agree up to $O(d^{-1/2})$ at a fixed horizon (Thm. 2.3)". I checked every entry at the cited item in local copies of NLS v1, LWF v2, WZF v5, GJKP v1, JP v2, DLS v2, SW v1 and He v1. The LWF cell is MODIFIED: "multiplies the vector iterate (eqs. (2.1), (3.1)); sensing matrix of model (3.3) in Ex. 3.4–3.5". LWF's theorems cover a general Wigner or i.i.d. matrix, and only the examples make it a sensing matrix (cc7 makes the same point). The intro wording is under cc6. |
| A4c | APPLIED | "Our argument belongs to the diagram method of [JP, GJKP], and the rules have antecedents there. Rule (i) parallels … [JP, Theorem 4.11]. Rule (ii) for single edges parallels … the proof of [GJKP, Lemma 6.23], and [GJKP, Proposition 6.26] produces matrices of two parallel walks, but from entrywise products of vectors. Theorem 4 adapts the first two to two-type rectangular arrays. The ingredients we did not find in [JP, GJKP] are the matrix multiplication rule for bundles …". Also: "For approximate message passing, [WZF, Lemma 2.12] reduces Lipschitz nonlinearities to comparisons of tensor-network values, assuming that the random matrix has bounded operator norm and that the maps are Lipschitz in the iterates. Our completion allows continuous maps of at most linear growth and uses no operator-norm bound on the iterates." |
| A4d | APPLIED | JP is pinned to arXiv:2404.07881v2. Both optional items applied. GJKP: "symmetric, strong cactus property, tight norm (Thm. 1.12)". DLS: "$D\Psi D$, $D$ a diagonal of random signs ($S$ in Def. 1)". |
| A4e | APPLIED | "continuous, polynomial growth, Lipschitz in the iterates (Thm. 2.4)"; WZF pinned to arXiv:2206.13037v5 (2022; v5 2024). |
| A4f | APPLIED-MODIFIED | Uses cc8's fuller wording: "nonseparable, bounded composition property; includes Lipschitz spectral maps shifted by a signal with generic singular vectors (Prop. 2.23)". LWF pinned to v2 (2025; v2 2026; the v2 date, 11 Sep 2026, was checked on the saved abs page). |
| A4g | APPLIED | Conclusion "(Thm. 4, Cor. 11)"; Nonlinearities "centered entrywise polynomial (Assump. 2, Thm. 4); …". |
| A4h | APPLIED | "continuous entrywise and spectral maps of at most linear growth, subject to a centering and two orthogonality conditions in the reference channels (Thm. 2)". The optional Random-input note is APPLIED-MODIFIED as "as in He et al., with the signal spectrum converging in probability (Sec. 2.1)". The cell states the hypothesis instead of the comparative word "weaker". |
| B1–B5 | no action (VERIFIED) | |
| C1, C2 | no action (VERIFIED) | |
| C3a | APPLIED | §6.4: "He et al. [He, (6)–(8)] use …", "Their equation [He, (12)] uses our $\sqrt n$ convention", "the left side of [He, (8)]", "… in [He, (2)–(3)] satisfy Theorem 2 with exactly the recursion [He, (10)] … is [He, (11)], … [He, (12)], … [He, (13)]". The §6 intro sentence "Numbers (2)–(13) … refer to [He]" is removed as redundant. Caption: "Numbers of sections, theorems, definitions and equations refer to the cited arXiv versions." The He row's bare "(2)–(3)" is covered by the caption. |
| C3b | APPLIED | The density $\rho$ is now $\varphi$: §2.2 "its density by $\varphi$", eq. (1), §6.2 "$\varphi(s)=2w(s)$", §6.3 "$\frac{\pi^2}{12}\int\varphi^3ds$". The sparsity keeps $\rho$. The local constant $\rho$ in §3.4's moment bound is also renamed $\kappa$. |
| C3c | APPLIED | The rank $r$ is now $\ell$: "$L=\sqrt{p/\ell}\,AB$, with $A$ of size $m\times\ell$ … $\ell/m\to\gamma$ … (He et al. write $r$ for the rank $\ell$)". §7.1: "$p^km^a\ell^bn^c/[m(\ell n)^k]$". |
| C3d | APPLIED-MODIFIED | Theorem 2: "for every continuous spectral function of at most linear growth that vanishes at zero". This is the class on which $[v]$ and the tests are defined, so the content is unchanged. "Primitive color" is replaced. §3.3: "Let $g$ be a color that is a standard Gaussian coordinate of the cell element, write $G$ for its matrix, and let the other cell variables be independent of $g$." §4: "the standard Gaussian color whose matrix is $N$". "Pure $g$ word" is now defined: "a word whose letters are all single edges of color $g$; from row to column it alternates $g$ and $g^*$ and has odd length." "Odd pure $g$ words" in §5.1 is KEPT, because words may also run row to row, so "odd" selects the row-to-column ones. |
| C3e | APPLIED | "Sections 3 and 5 prove Theorem 2, Section 4 illustrates the argument on the first feedback cycle of a cubic iteration, and Section 6 verifies the conditions of Theorem 2 for the denoisers of Theorem 1." |

Consolidated fixes 1–7 are covered above: 1 = A1k, 2 = A4h, 3 = A4b, 4 = A4c, 5 = A4d–A4g, 6 = C3a, A1l, C3b and C3c, 7 = A1b, A2d, A2e, A1f, A3d and A1l(i).

## Claims-check findings

| # | Disposition | New text / reason |
|---|---|---|
| 1 | APPLIED | "Corollary 3 shows that, for the Gaussian-product model of robust principal component analysis with Bernoulli–Gaussian noise, the recovery regimes and noise threshold that He et al. derived from their state evolution describe the actual iterates …" |
| 2 | APPLIED | Same text as A3d(2). |
| 3 | APPLIED | Same text as A4h. |
| 4 | APPLIED | Same text as A4e. |
| 5 | APPLIED-MODIFIED | Intro: "Speicher and Wendel [SW] prove a Gaussian equivalence for entrywise polynomials of orthogonally invariant matrices." Table: State "one or several matrices"; Random input "symmetric orthogonally invariant (Thm. 4); several, possibly correlated (Secs. 6, 8)"; Nonlinearities "… multivariate (Secs. 6, 8)". I added SW §8 (correlated, jointly invariant; Thm. 14, Cor. 15) from the source, so "independent" is dropped. |
| 6 | APPLIED-MODIFIED | Merged with A4b's optional wording: "None of these results applies directly to He et al.'s iteration (Table 1). There the noise matrix is added to the signal and enters every step inside the entrywise and singular value maps, rather than multiplying an iterate as a data or sensing matrix does in approximate message passing; the iterates are $m\times n$ matrices, and the two kinds of maps alternate." |
| 7 | APPLIED | §8: "In these settings the random matrix acts on the iterate. Here the noise matrix is added to the signal, both estimators act on residuals of this direct observation, and we compare those residuals to the two reference channels." |
| 8 | APPLIED | Same text as A4f. |
| 9 | APPLIED | "This paper adds a proof of the conjecture at every fixed iteration, a comparison theorem for such alternations and the consequence for robust principal component analysis; the tool is the pair of multiplication rules in Theorem 4." |
| 10 | APPLIED | Same text as C3a. |
| 11 | APPLIED | Caption: "The closest results we found on iterations driven by one random matrix …". §8: "Table 1 compares the closest results we found." |
| 12 | APPLIED | "[GJKP, Sections 3, 5 and 6]" |
| 13 | APPLIED | "Some of He et al.'s experiments estimate the correction coefficients from data …" |
| 14 | APPLIED-MODIFIED | §1: "He, Chen, Ma, Zhang and Yuan [He] studied, for direct denoising, an alternation of the two kinds of estimation that He, Ma and Yuan [HMY] had developed for compressive robust principal component analysis." This follows He v1: "we study this construction [HMY] for direct … denoising without a sensing operator". §8: "He et al. gave the iteration for direct denoising, the channel recursion and the conjecture. The alternating construction comes from the compressive model of He, Ma and Yuan [HMY], …". |
| 15 | APPLIED | "in both, the first-order state is a vector" |
| 16 | OUT OF SCOPE | Concerns the abstract (the brief says to ignore it). Not touched. |

## Other changes (layout and consistency)

- **Table 1 layout.** It is now `\scriptsize` with `[!t]` and new column widths. At `\footnotesize` with seven columns it floated past the references to page 24.
- **Bibliography.** `\itemsep` was changed from 1pt to 0pt.
- **Version pins.** Besides JP, WZF and LWF, these are now pinned: DLS v2 (2022; v2 2023), GJKP v1, MCHS v5 (2024; v5 2025), NLS v1 and SW v1. Each href points to the versioned abs page. He was already pinned to v1.
- **Trims to keep 23 pages (no content lost).**
  - §8 "Open questions" drops "Our comparison holds at each fixed iteration as the dimension grows." This repeats §1 "Results".
  - The §8 HMY sentence is shortened.
  - The §2.4 rank note is shortened to the parenthesis quoted under C3c.

## Open points

- A second cold check of the new Table 1 entries (the column and the NLS row) before release would be prudent. I verified them myself against the local source copies, but no independent reviewer has.
- Table 1 needs `\scriptsize`. Returning to `\footnotesize` would need a float page and would probably add a page.
- §6 uses $s$ both as the spectral variable (§6.2–6.3) and as the scalar prior draw (§6.4, where it is explicitly redefined). Neither report flagged this, and I left it unchanged.
