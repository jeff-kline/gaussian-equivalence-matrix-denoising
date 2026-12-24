# Claims-consistency check, commit 18a7e72 (paper/main.tex, README title + intro)

Scope: abstract, README intro, paper Introduction, Sections 2 and 8. PDF rebuilt in a scratch copy with pdflatex. Sources read as arXiv PDFs (latest version served).

**Clean items.** README title matches. README intro abstract is identical to the paper abstract (diff after TeX spellings). Theorem 1, Theorem 2, Corollary 3, Theorem 4, Section 4, Table 1 and every section reference in the Introduction and Section 2 match the built numbering. He et al. Conj. 1 (11)-(13), Remark 1, (8), (17), (53)-(55), Secs. III-B and V match the source. No surface claims "first". The credit to He et al. for the regimes and threshold is correct. No finding is a false theorem claim in the approved abstract.

## Findings (most important first)

1. **§1 "Results", Cor. 3 sentence: overstates.** "recovery regimes and noise threshold that He et al. derived for robust principal component analysis describe the actual iterates". Cor. 3(b) covers only the Gaussian-product model (2) with Bernoulli-Gaussian noise, 0<γ,ρ<1, under He Thm 1's hypotheses. The abstract does say "Gaussian-product model".
   Fix: "... derived for the Gaussian-product model of robust principal component analysis ...".

2. **§1 "Results", last sentence: contradicts Cor. 3(b).** "All results concern a fixed number of iterations", while the sentence before uses a sequential limit t→∞.
   Fix: "The comparisons are at a fixed number of iterations, and Corollary 3(b) lets that number grow after the dimension. Throughout, the tuning parameters are deterministic; we do not address optimality ...".

3. **Table 1, "This paper" row, Nonlinearities: overstates.** "continuous entrywise and spectral maps of at most linear growth (Thm. 2)" omits the channel conditions, although the DLS row lists "divergence-free".
   Fix: add "with centering and two orthogonality conditions".

4. **Table 1 WZF cell: overstates WZF's generality.** It says "Lipschitz in the current iterate (Thm. 2.4)". Source: "is Lipschitz in its first t arguments", that is, in all iterate arguments (same in Thms 2.8, 2.21, 2.22).
   Fix: "Lipschitz in the iterates".

5. **Speicher-Wendel understated (Table 1 row and §1 "What is new").** "one centered entrywise polynomial", "one matrix". Their §6 (Thm 12, Cor. 13) extends to multivariate functions of several independent orthogonally invariant matrices: "We can extend our investigations to functions of several independent matrices."
   Fix (table): "one or several independent matrices"; "centered entrywise polynomial (Assump. 2; multivariate in Sec. 6)". Fix (intro): "for entrywise polynomials of orthogonally invariant matrices".

6. **§1 "What is new", "None of these results applies directly": two of the three reasons do not hold for LWF.** "its iterates are m×n matrices, it alternates entrywise and singular value maps": LWF Ex. 3.5 has matrix-encoded iterates with spectral denoising, as the table itself says, and LWF also covers separable maps. The third reason (same noise matrix, no separate sensing matrix) is the real one, but LWF's W is also reused. The distinction is that S is added to the signal and does not multiply the state.
   Fix: "None of these results applies directly to He et al.'s iteration, in which the random matrix is added to the signal and does not multiply a state, and the iterates are m×n matrices passed through both entrywise and singular value maps (Table 1)."

7. **§8, "In these settings a sensing operator enters the iteration": overstated.** The antecedent includes LWF, whose universality theorems are for AMP driven by a general Wigner or i.i.d. matrix W (Thms 2.9, 2.12, 3.3), not necessarily a sensing operator.
   Fix: "In these settings the random matrix acts on the iterate."

8. **Table 1 LWF cell, imprecise.** "includes spectral maps with generic singular vectors (Prop. 2.23)". In Prop. 2.23 the generic singular vectors belong to the signal shift Θ*, not to the maps, and the maps are "BCP-approximable" Lipschitz functions.
   Fix: "includes Lipschitz spectral maps shifted by a signal with generic singular vectors (Prop. 2.23)".

9. **§1 "What is new" vs "Results": different lists of principal results.** "Results" names Thm 1, Thm 2 and Cor. 3. "This paper adds" names the conjecture proof, the comparison theorem and Thm 4, and drops Cor. 3. The abstract and README name Thm 1, Thm 2 and Cor. 3, with the graph expansion as the key step.
   Fix: "This paper adds a proof of the conjecture at every fixed iteration, a comparison theorem for such alternations and the robust PCA consequence; the tool is the multiplication rules of Theorem 4."

10. **§6.4: wrong-looking equation numbers (outside the listed surfaces, but a real labelling error).** "(2)--(3) satisfy Theorem 2 with exactly (10)... entry law is (11)... comparison is (12)... is (13)" refers to He's equations without saying so. In this paper (2) is the PCA model (eq:pca-model), and there is no (10)-(13). "Equation (12)" and "their (8)" in the first paragraph of §6.4 are the same pattern.
    Fix: write "He et al.'s (2)-(3)", "their (10)", "their (11)-(13)". In the Table 1 caption add "equation" to "Section, theorem and definition numbers refer to each cited paper".

11. **Table 1 caption and §8, "Closest results": unscoped superlative.** The table is the closest work found, not a proven closest set.
    Fix: "The closest results we found ...".

12. **§8, GJKP section pointer.** "[Sections 3 and 6] ... prove universality results for vector iterations". Their universality theorems are in Section 5 (Thm 5.1 = Thm 1.6, and Thm 5.3).
    Fix: "Sections 3, 5 and 6".

13. **§8, "He et al.'s experiments estimate the correction coefficients from data": over-general.** True of §V (SURE). Their Fig. 3 experiment says "we use the input variances and correction parameters prescribed by SE".
    Fix: "Some of He et al.'s experiments ...".

14. **§1, first paragraph: attribution.** "He et al. proposed alternating the two kinds of estimation". He et al. say they "study this construction" from [23] (He-Ma-Yuan) for direct denoising.
    Fix: "He et al. [He] studied, for direct denoising, an alternation of the two kinds of estimation, after [HMY]".

15. **§1, "in both, the state is a vector" (JP, GJKP).** Correct for their first-order methods. JP also analyses belief-propagation messages indexed by ordered pairs (Thm 5.1), which §8 mentions.
    Fix (optional): "in both, the first-order state is a vector".

16. **Abstract (approved; for the author to judge, low).** (a) "Beyond that, we assume only ..." omits that the limiting signal law has nonzero second moment (p>0, §2.1; He also has p_L>0). Minimal change if wanted: "to a nonzero compactly supported law". (b) "Any alternation of continuous entrywise and spectral denoisers ..." leaves out v_j(0)=0 and positive reference variances (Thm 2). This is a summary-level omission; I would not reopen the abstract for (b) alone.

## "New / did not find" sentences

- "This paper adds a proof of the conjecture at every fixed iteration": no "first" wording. The table cannot show absence of another proof, and the paper does not claim it.
- "The ingredients we did not find there are ...": properly scoped to JP and GJKP. I did not exhaustively check GJKP or JP for the three ingredients, so I do not certify the absence.
- "None of these results applies directly": the conclusion is consistent with the sources read; the stated reasons need finding 6.
- "Closest results": finding 11.
- "Diagram expansions of iterative algorithms are known": supported (JP, GJKP).

## Table 1, cell by cell

| Row | Random input | State | Nonlinearities | Reused | Conclusion |
|---|---|---|---|---|---|
| He | OK | OK | OK | OK | OK |
| Jones-Pesenti | OK ("Wigner"; "null model without any hidden signal") | OK | OK (Def. 4.13 "polynomial") | OK | OK (Thms 4.14, 4.18) |
| Gorini et al. | OK ("strong cactus property"; punctured delocalized orthogonal) | OK | OK (Def. 1.1) | OK | OK (Thms 1.12, 1.13) |
| Dudeja-Lu-Sen | OK ("M = SΨS") | OK | OK ("continuously differentiable Lipschitz"; Assumption 2) | OK | OK |
| Wang-Zhong-Fan | OK (Defs 2.3, 2.6, 2.18, 2.20) | OK | OVERSTATES (finding 4) | OK | OK |
| Lovig-Wang-Fan | OK (Assump. 2.2, 3.2) | OK | imprecise (finding 8) | OK | OK (Thms 2.9, 2.12, 3.3) |
| Speicher-Wendel | OK for Thm 4; UNDERSTATES for §6 | UNDERSTATES | UNDERSTATES (finding 5) | OK | OK |
| This paper | OK (weaker than He's a.s. hypothesis) | OK | OVERSTATES (finding 3) | OK | OK |

Quotes relied on: He §II "bi-rotationally invariant", "entries of S are i.i.d.", Conj. 1 and Thm 1; JP Assumption 2.1 and §2; GJKP Thm 1.6, Thm 1.12, Def. 1.1; DLS Def. 1, Thm 1 hypothesis 3; WZF Thm 2.4(1); LWF Assumption 2.2/3.2, Prop. 2.23; SW Thm 4, Assumption 2, §6.

## §8 prose citations

HMY (linear sensing, two i.i.d. error assumptions), Dabo-Male, Bernard-Hruza (Prop. 3, pointwise phase-equivariant maps), Muca Cirone et al. (Hadamard products of graph operators) and Nguyen-Lu-Sen (rank-one versus Gaussian sensing) are consistent with what I read (abstracts and the named statements). Male was checked at abstract level only. Troiani et al. and Pourkamali-Macris were not opened; the origin of the shrinker is as He et al. cite it.
