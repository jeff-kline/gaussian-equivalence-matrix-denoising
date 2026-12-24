Model: claude-opus-5-5 · reasoning effort: max

# Proof examination: `paper/main.tex` at commit 18a7e72

**Prior assessments I saw.** Yes. The coordinator context copied into my brief included the owner's pasted assessment of the work, and the auto-memory index. I ignored both. [Sentence shortened in the release copy: the quoted private assessment is omitted.] I deliberately did not open the prior review of the source modules. I used the change log only as a list of passages to examine; I did not take its own checks as evidence.

**Scope and method**
- **Target.** `git log -1` is 18a7e72, and the working tree is clean. `paper/main.tex` is byte-identical to `git show 18a7e72:paper/main.tex`. Three pdflatex passes on a scratch copy gave 0 errors, 0 warnings, no undefined references and 23 pages. Line numbers below are for this file.
- **He et al.** I downloaded arXiv:2611.29179v1 (PDF and LaTeX source). The PDF is byte-identical to the copy the editor used. I confirmed equation numbers (2)–(17) and (53)–(55) against the PDF text and took formulas from the source.
- **Modules.** I ran word-level diffs (`git diff --no-index --word-diff`) of §3.4 against D, §3.3 + §5.1 against W §§1–2, §§5.2–5.5 against X, and §6 against R. I also diffed against the previous draft c0056f3 to see which changes are new in this commit.
- **Table sources.** Two lookup agents (Sonnet) returned verbatim statements from the arXiv LaTeX sources. Versions read: JP v2, GJKP v1, SW v1, MCHS v5, DLS v2, WZF v5, LWF v2, NLS v1. I judged every cell myself. I re-checked the load-bearing quotes against the downloaded sources: LWF Prop. 2.23 and Ex. 3.4–3.5, the WZF phrase "Lipschitz in its first t arguments", and the expansion in GJKP's proof of Lemma 6.23.
- I ran no Python and no numerics. I recomputed every identity in §4 by hand, as shown below.

## Verdict summary

| # | Item | Location | Verdict |
|---|---|---|---|
| A1a | Cubic error identity | §4, eq. (3) | VERIFIED |
| A1b | Condition 1 and variance | §4, eq. (4), l.314 | VERIFIED (stated reason EXPOSITORY) |
| A1c | e₁ and ‖e₁‖² = r₁ | §4 Step 1, l.320–324 | VERIFIED |
| A1d | Rule-(ii) products and the formula for [s³] | §4, l.326–334, eq. (5) | VERIFIED |
| A1e | v₁ orthogonality, h₂ = c²+βτ³, Marchenko–Pastur check | §4, l.335 | VERIFIED |
| A1f | "Without the correction …" | §4, l.335 | VERIFIED (last sentence EXPOSITORY) |
| A1g | Cell structure of e₁e₁*e₁; w₂ at a cell | §4 Step 2, l.338 | VERIFIED |
| A1h | Hermite expansion of e₂; letter classification; e₂ ⊥ 𝓗 | §4, l.340–349 | VERIFIED |
| A1i | ⟨J_n e₂, S⟩ and ⟨J_n e₂, E₁⟩ limits | §4, l.352–355 | VERIFIED |
| A1j | Diagonal of M_B M_{g*}: mean zero, O(1/n) | §4, l.356 | VERIFIED |
| A1k | "spectral statistics of L+E₂ match …" | §4, l.356, last sentence | GAP (as literally stated) |
| A1l | Notation and scope wording in §4 | l.304, 322–356 | EXPOSITORY |
| A2a | §3.1 Examples | l.186–187, Fig. 1 | VERIFIED |
| A2b | §3.2 Examples of the rules | l.234–243 | VERIFIED |
| A2c | Theorem 4 against D-statement | l.214–227 | VERIFIED |
| A2d | "either extends … or cancels" | l.229 and l.49 | EXPOSITORY |
| A2e | "either inside bundles … or inside long paths" | l.49 | EXPOSITORY |
| A3a | Transcription of He's quantities | §7.3, eq. (6), l.510–525 | VERIFIED |
| A3b | Corollary 3(a) | §2.4, l.158; §7.2 | VERIFIED |
| A3c | Corollary 3(b) and the sequential-limit proof | §2.4, l.159–164; §7.3 proof | VERIFIED |
| A3d | Credit to He et al. | l.168, §7.3 | VERIFIED (two EXPOSITORY suggestions) |
| A4a | "What is new": statements about prior work | §1, l.52 | VERIFIED |
| A4b | "None of these results applies directly …" | §1, l.52; Table 1 | VERIFIED (claim); GAP (Table 1 does not show why LWF is excluded) |
| A4c | "This paper adds … the multiplication rules" and "ingredients we did not find there" | §1, l.52 | VERIFIED as absence claims; EXPOSITORY (antecedents) |
| A4d | Table 1 rows: He, JP, GJKP, DLS | l.540–543 | VERIFIED (JP version EXPOSITORY) |
| A4e | Table 1 row: WZF | l.544 | EXPOSITORY (misstated condition, version) |
| A4f | Table 1 row: LWF | l.545 | EXPOSITORY (genericity wording, version) |
| A4g | Table 1 row: SW | l.546 | EXPOSITORY (wrong item cited) |
| A4h | Table 1 row: "This paper" | l.547 | GAP (overstates Theorem 2) |
| B1 | D → §§3.1–3.4, incl. the contraction rule for composite letters | §3 | VERIFIED |
| B2 | W §1 → §3.3: matching of the entrywise and matrix descriptions, bin paragraph | §3.3 | VERIFIED |
| B3 | W §2 → §5.1 | §5.1 | VERIFIED |
| B4 | X → §§5.2–5.5; Theorem 2 statement | §2.3, §5 | VERIFIED |
| B5 | R → §§6.1–6.4; §6.5 positivity | §6 | VERIFIED |
| C1 | Theorem 2 follows from §§3, 5 | — | VERIFIED |
| C2 | Theorem 1 and Corollary 3 follow | §§6–7 | VERIFIED |
| C3 | References, notation, circularity | whole paper | VERIFIED (no dangling refs, no circularity); notation EXPOSITORY |

I found nothing FALSE.

---

## A1. §4, the worked example (l.303–356)

**A1a. Eq. (3): VERIFIED.**
- With s² = 1: (s+w)³ = s + 3w + 3sw² + w³, and 3σ²(s+w) = 3(1+h)(s+w).
- So u(s+w) = θ[−2s + 3s(w²−h) + (w³−3hw)], and s − u(s+w) = (1+2θ)s − 3θs(w²−h) − θ(w³−3hw).
- Also w²−h = h·He₂(w/√h), w³−3hw = h^{3/2}He₃(w/√h), and θσ³He₃(y/σ) = θ(y³−3σ²y).

**A1b. Eq. (4) and condition 1: VERIFIED. The stated reason is EXPOSITORY.**
- Ee² = (1+2θ)² + 9θ²·Var(w²) + θ²h³·E He₃² = (1+2θ)² + 18θ²h² + 6θ²h³.
- Ee = 0 because each term is centered. E(ew) = 0 because each term is orthogonal to w: s and s(w²−h) have E s = 0, and He₃ ⊥ He₁.
- l.314 instead says "The three terms are orthogonal, so Ee = E(ew) = 0". Mutual orthogonality gives (4), not condition 1.
- **Fix:** "Each term is centered and orthogonal to w, so Ee = E(ew) = 0 for every θ. The terms are mutually orthogonal, which gives (4)."

**A1c. Step 1: VERIFIED.**
- h₁ = p = c² and w = cg, so w/√h = g, w²−h = c²√2·h₂(g) and w³−3hw = c³√6·h₃(g). This gives the displayed e₁.
- E₁,ij = S_ij − u₁(S_ij + cG_ij) is the single-edge array of e₁(S_ij, G_ij), so E₁ = J_n e₁ holds exactly.
- e₁ ⊥ g (this is E(ew) = 0), and ‖e₁‖² = (1+2θ₁)² + 18θ₁²c⁴ + 6θ₁²c⁶ = r₁.

**A1d. Rule-(ii) products and eq. (5): VERIFIED.**
- **First identity.** In M_{B*}M_{B′}, the letter B* runs column → row, so b_j = b₀. The contraction occurs iff B′ = B, with Q = ∅ and c = b₀. Summing gives M_xᵀM_x = √b₀ M_{x*x} + b₀τI.
- **Second identity.** In M_B M_{B′*B″}, b_j = 1, and the contraction occurs iff B′ = B, with Q = B″ and c = b₀^{−1/2}. This gives M_{xx*x} + b₀^{−1/2}τM_x.
- **Sanity checks.** Both match a direct computation for x = g: the diagonal of GᵀG/n is ≈ m/n, and in (M_gM_{g*g})_{ij}, the l = i part of the sum is g_ij/√m.
- **Eq. (5).** [s³]\(A) = UΣ³Vᵀ/n = AAᵀA/n = √n M M ᵀM, so M_x(M_xᵀM_x) = √b₀ M_{xx*x} + (1+b₀)τM_x.
- **Error terms.** The rule-(ii) errors are O(n^{−1/2}) in ‖·‖_F/√n. Multiplied by ‖M_x‖_op ≤ n^ε (Theorem 4(iii)), they stay O_P(n^{−1/2+ε}) in |·|. Replacing b₀ by β costs o(1)·O_P(1).

**A1e. Condition 2 and h₂: VERIFIED.**
- [v₁]\(X₁) = √β X_{xx*x} + o_P(1), and length-3 words are asymptotically orthogonal to length-1 words.
- Independent check (in the example L = cG, l.307):
  - R = cG + √r₁N has i.i.d. N(0,τ) entries, so cG = (c²/τ)R + W with W independent of R.
  - Hence ⟨L,[v₁]\(R)⟩ and ⟨√r₁N,[v₁]\(R)⟩ both tend to multiples of ∫s·v₁ dμ = (1+β)τ² − (1+β)τ² = 0.
  - ∫v₁² dμ = (1+3β+β²)τ³ − 2(1+β)²τ³ + (1+β)²τ³ = βτ³.
  - Hence h₂ = c² + βτ³. The moments τ, (1+β)τ², (1+3β+β²)τ³ are the Marchenko–Pastur (Narayana) moments for ratio β.

**A1f. "Without the correction …": VERIFIED. The last sentence is EXPOSITORY.**
- H₂ = L − [s³]\(X₁) does contain −(1+β)τE₁.
- "Condition 2 removes exactly the component of the output along the noise letter" is imprecise. The subtraction removes the whole length-one part (1+β)τ(cg+e₁), so the g-component goes too. Condition 2 is what fixes the coefficient: it requires the e₁-component to vanish.
- **Fix:** "Condition 2 forces the coefficient of s to remove the length-one part, which is proportional to x = cg+e₁. In particular it removes the component along the noise letter."

**A1g. Step 2, cell structure: VERIFIED.**
- In BB′*B″ the internal vertices are a column k ≠ j and a row l ≠ i. Normalization is √(mn), and the cells used are (i,k), (l,k) and (l,j), never (i,j).
- xx*x is a finite combination of distinct long factors with norm² τ³. Under the scalar description it is τ^{3/2}Z with Z ⊥⊥ (s,g), so w₂ ~ N(0, h₂).

**A1h. Hermite expansion of e₂: VERIFIED.**
- The addition formula He_n(αx+α′y) = Σ C(n,k) α^k α′^{n−k} He_k(x) He_{n−k}(y) holds when α²+α′² = 1. I checked it by expansion for n = 2 and n = 3.
- Here α = c/√h₂ and α′ = −√β τ^{3/2}/√h₂.
- Every term is a single edge of a color other than g, or a bundle:
  - s and s·He₂(g) are single edges;
  - s·g·Z is the edge sg in parallel with long factors;
  - s·He₂(Z) and He₃(Z) are bundles of two or three long factors;
  - He₂(g)·Z and g·He₂(Z) are bundles with a direct edge.
- No single long factor appears. For Z = Σc_A Z_A with Σc_A² = 1, Wick's formula gives E[Z³Z_D] = 3c_D, so the first-chaos part of Z³ is exactly 3Z and He₃(Z) = Z³ − 3Z has none. He₂(Z) is even, so it has none either.
- Regression check: ψ = (Cov(ψ,w₂)/h₂)·w₂ + ψ⊥ with ψ⊥ ⊥⊥ (s, w₂). So E(e₂ψ) = 0 for every ψ ∈ 𝓗, and ‖e₂‖² = r₂ by (4).
- **EXPOSITORY (l.356):** "its entries depend on G_ij through He₂(g) and He₃(g)" leaves out the g·Z, g·He₂(Z) and He₂(g)·Z terms. **Fix:** add "and through products of g with long factors".

**A1i. Inner-product limits: VERIFIED.**
- E(e₂s) = 1+2θ₂, since the other two terms of e₂ have mean zero against s.
- E(e₁e₂) has three nonzero terms:
  - (1+2θ₁)(1+2θ₂);
  - 9θ₁θ₂c²h₂·E[He₂(g)He₂(ŵ)] = 9θ₁θ₂c²h₂·2α² = 18θ₁θ₂c⁴;
  - θ₁θ₂c³h₂^{3/2}·E[He₃(g)He₃(ŵ)] = θ₁θ₂c³h₂^{3/2}·6α³ = 6θ₁θ₂c⁶.
- Every other cross term contains a factor E s = 0.

**A1j. Diagonal of M_B M_{g*}, B = g∥A: VERIFIED.**
- X_B(i,k) = g_ik X_A(i,k), so the diagonal entry is n^{−1}Σ_k g_ik² X_A(i,k).
- Its mean is zero: X_A(i,k) does not use cell (i,k), so it is independent of g_ik and centered.
- Counting bound: the shared vertices are the join u and the coincidence x = y, so c = 2. Vertex u keeps A's last edge, so h = 0. The bound O(n^{1+h−c}) gives O(n^{−1}) in squared M-norm.
- Direct check of the constant part: E(n^{−1}Σ_k X_A(i,k))² = n^{−1}E X_A². For k ≠ k′ the two path copies would need equal edge sets, hence equal endpoints, so those terms vanish.

**A1k. Closing sentence (l.356): GAP as literally stated. Fix is trivial.**
- "Hence the spectral statistics of L+E₂ match those of cG+√r₂N, as Theorem 2 asserts for maps in its class."
- E₂ is the actual array S − u₂(S+H₂), defined in §2.3.
- The example computed only the ideal error: it substituted J_n w₂ for H₂ (l.340). Its own opening (l.304) says that cubing an actual iterate with an error small in |·| is not controlled.
- The paper omits W §4, so the statement about the actual E₂ under cubic maps is not proved anywhere in it.
- What the example does establish is the statement for X₂ = J_n(cg+e₂), via the transfer of Section 5.1.
- **Fix:** "Hence the spectral statistics of the ideal input X₂ = J_n(cg+e₂) match those of cG+√r₂N (Section 5.1). Theorem 2 asserts the same for the actual iterates when the maps are in its class."

**A1l. EXPOSITORY items in §4.**
- **(i) "M_{X₂}" (l.356) is undefined.** M_P is defined only for words. Fix: "products of X₂/√n and its transpose".
- **(ii) h₂ has two meanings in §4.** It is the step-2 variance and also the normalized Hermite h₂(g) (l.322–349). h also denotes the multiplicity in Theorem 4(i) and the isolated-vertex count in §3.4. Fix: write normalized Hermites as He_k/√k! or as 𝗁_k.
- **(iii) s has two meanings.** It is the noise variable and also the spectral dummy variable in [s³] and v₁(s). Fix: use x for the spectral variable.
- **(iv) "using only Theorem 4 and Section 3.3" (l.304) is too narrow.** The example also invokes §5.1 (l.335, l.356) and §5.2 (l.349).

## A2. §3 examples and Theorem 4

**A2a. §3.1 Examples (l.186–187): VERIFIED.**
- X_g = G.
- X_{gg*}(i,i′) = n^{−1/2}Σ_k g_ik g_i′k for i ≠ i′, and 0 on the diagonal (no injective assignment).
- X_A(i,j) for A = gg*g sums over l ≠ i and k ≠ j, normalized by √(mn), and never uses cell (i,j).
- a(A∥A) = a(A)²·2! = 2.

**A2b. §3.2 Examples of the rules (l.234–243): VERIFIED.**
- GGᵀ/n = M_{gg*} + I + error. Off the diagonal this is exact; on the diagonal the error is Σ_k g_ik²/n − 1 = O_P(n^{−1/2}).
- M_g M_{g*g} = M_{gg*g} + b₀^{−1/2}M_g + error. I recomputed this directly: the l ≠ i part is M_{gg*g}, and the l = i part is ≈ g_ij/√m.
- X_A ⊙ X_A = 1 + √2·X_{A∥A} + O(n^{−1/2}): creation gives √2, and removal gives the all-ones array.

**A2c. Theorem 4 against D-statement: VERIFIED. Nothing is dropped or strengthened.** The changes are:
- the two opening sentences are reordered;
- the items carry labels;
- a pointer to §3.1 is added;
- "in the finite span" is added in (i). This is a restriction, consistent with theorem.md ("D uses the finite linear span … for exact color multiplication"). It was already in draft c0056f3, and the change log does not list it.

Items (ii) and (iii) are verbatim. The Scope paragraph is accurate.

**A2d. EXPOSITORY (l.229, and l.49 in §1).** "a letter either extends the word or cancels its first letter" misdescribes rule (ii). The concatenation term is always present, and the contraction is added when the word begins with the exact reverse. **Fix:** "a letter always extends the word, and when the word begins with its exact reverse it also cancels that letter".

**A2e. EXPOSITORY (l.49).** "reaches a spectral step either inside bundles … or inside long paths" leaves out single-edge letters. For example, the color s in e₁ reaches the spectral step as a single edge. **Fix:** "inside letters (single edges or bundles), which matrix products treat as indivisible, or inside long paths".

## A3. §2.4 and §7: Corollary 3 and He et al.'s quantities

**A3a. Transcription: VERIFIED against the v1 source.**
- ā_s(x) = M_s(p_s x)/(p_s x) and ā_L(x) = M_L(px)/(px), with Ψ̄_s = xā_s/(1−ā_s) = Φ_s(p_s x)/p_s. This is [He,(16)]; I checked the identity algebraically.
- d_L = lim_{τ↓0} a_L(τ) ([He, Lemma 1]), and d_s, D = d_L+d_s and Δ_s = sup ā_s − d_s are as defined after [He, Lemma 2].
- d_L = γ(1+β−βγ) and d_s = ρ are [He,(53)].
- ζ_c and the extended inverse (0 on [d_L,1], ∞ at 0) are [He,(17)] verbatim. The source is unambiguous, so the garbled text extraction is irrelevant.
- The three regimes match [He, Theorem 1].
- γ_loc and γ_all match [He,(54)–(55)]. I re-derived both: D = 1 ⇔ βγ² − (1+β)γ + (1−ρ) = 0, with discriminant (1−β)² + 4βρ. The smaller root is the relevant one, because d_L is increasing on (0,1) ⊂ (0,(1+β)/(2β)). γ_all replaces ρ by ρ+Δ_s.
- He's reading of the regions (locally attracting below γ_loc; recovery for every ζ below γ_all; ζ > ζ_c in between) matches the source.
- The model in (2) matches [He, §V]. ζ = p_s/p and U_{n,t} matches He's "maximum of the two extrinsic MSEs normalized by their respective signal powers".

**A3b. Corollary 3(a): VERIFIED.**
- I recomputed the corrected-error algebra: E(s − C(s+√hz))² = M(h−M)/h ÷ ((h−M)/h)² = Φ_s(h) = r_t, using E[(s−F)(R−s)] = −M.
- R_s^{t+1} − S = L − L^{t+1}, and the step-(t+1) entry law gives |L−L^{t+1}|² → h_{t+1}.
- Positivity at every finite step is proved in §6.5.

**A3c. Corollary 3(b): VERIFIED.**
- U_{n,t} → u_t in probability for each fixed t.
- If u_t → 0, then u_t < ε/2 for t ≥ T₀, so the inner limsup is 0.
- Otherwise u_t > 2ε along a subsequence, and there the inner limit is 1.
- So recovery in the sequential limit is equivalent to (r_t, h_{t+1}) → 0, which is equivalent to (τ_s^t, τ_L^t) → (0,0). Then [He, Thm 1] applies, with He's recursion started at τ_L¹ = p_L in the same entrywise-first order.
- The three bullets are exhaustive under the exclusion of D = 1 when Δ_s > 0.

**A3d. Credit: VERIFIED. l.168 is accurate.**
- Corollary 3(b) already assumes "the hypotheses of [He, Theorem 1] for this model".
- **EXPOSITORY (1).** Say which of those hypotheses hold automatically:
  - β ∈ (0,1] (§2.1, l.56), as He's Theorem 1 requires;
  - 0 < d_L < 1, since 1 − d_L = (1−γ)(1−βγ) > 0;
  - 0 < d_s = ρ < 1.
  
  What is left is the standing assumptions of He's Lemmas 1–2 for these priors, with d_L and d_s taken from He's appendix, plus D ≠ 1 when Δ_s > 0. If Δ_s(ρ) > 0, the last condition removes exactly the curve γ = γ_loc(ρ;β), because the other root of D = 1 is ≥ (1+β)/(2β) ≥ 1. He does not state the sign of Δ_s for this prior in the passage around (53)–(55), so keep the conditional.
- **EXPOSITORY (2).** l.43, "All results concern a fixed number of iterations", conflicts with Corollary 3(b), which lets t → ∞ after n → ∞. **Fix:** "All results are proved at a fixed number of iterations. Corollary 3(b) then lets the iteration count grow after the dimension."

## A4. "What is new" (§1, l.52) and Table 1 (l.534–551)

**A4a. Statements about prior work: VERIFIED.**
- **JP.** JP is a symmetric Wigner model (Assump. 2.1). Lemma 4.10 and the abstract classify the diagrams and show that "all diagrams with cycles are negligible". The state is a vector (Def. 4.13).
- **GJKP.** GJKP builds w- and z-bases (Defs. 3.4–3.5), including 2-root "matrix diagrams" (Notation 3.1), for random and deterministic matrices. Its state is "a vector state x ∈ ℝⁿ".
- **DLS, WZF, LWF.** These cover structured and independent-entry matrices, and LWF Prop. 2.23 covers spectral maps.
- **SW.** SW treats one centered polynomial f, applied entrywise to a symmetric orthogonally invariant matrix (Thm 4, Cor. 11).

**A4b. "None of these results applies directly …": the claim is VERIFIED. GAP in support: the table it cites does not show why LWF fails to apply.**
- **The claim is true, and the three listed features together exclude every cited work.**
  - In the AMP results the random matrix multiplies the iterate: z_t = W u_t − (Onsager terms) in DLS (2), WZF (eq:AMPz, eq:AMPrectz) and LWF §§2–3.
  - JP, GJKP, DLS and WZF have vector states and no singular-value maps.
  - LWF's W is the measurement matrix of the sensing model (3.3) ("any i.i.d. measurement matrix", Ex. 3.4; Ex. 3.5 uses the same model), so it fails "no separate sensing matrix".
  - SW is one entrywise step.
  - None of them covers a noise matrix that is added to the signal and then enters entrywise and singular-value maps at every step.
- **What Table 1 shows.**
  - The LWF row reads "vector, may encode a matrix (Ex. 3.5)", "includes spectral maps … (Prop. 2.23)", "independent entries, symmetric or rectangular", "Reused: yes". That is the same profile as He et al. on two of the three features. Nothing in the row shows the one that excludes LWF, namely that W is a sensing operator multiplying the vectorized iterate.
  - NLS has d×d matrix iterates, spectral denoisers and an O(d^{−1/2}) universality theorem (Thm 2.3). It is not in the table.
  - §8 (l.556) does state the distinction in prose: "In these settings a sensing operator enters the iteration. Here both estimators act on the residuals of a direct additive observation." But l.52 sends the reader to the table.
- **Fix.**
  - Add a column "How the random matrix enters". Suggested entries:
    - "multiplies a vector iterate" (JP, GJKP, DLS, WZF);
    - "sensing matrix multiplying the vectorized iterate (Ex. 3.4–3.5)" (LWF);
    - "argument of one entrywise map" (SW);
    - "added to the signal; inside the entrywise and singular-value maps at every step" (He, this paper).
  - Add an NLS row: "rank-one quadratic sensing vs. Gaussian sensing; d×d matrix state; smooth bounded spectral denoisers; O(d^{−1/2}) universality at fixed depth (Thm 2.3)".
  - Optionally, borrow l.556's wording at l.52: "… and the same noise matrix is added to the signal and enters every step inside those maps, rather than multiplying an iterate as a sensing or data matrix does in AMP."

**A4c. Novelty attributions: VERIFIED as absence claims. EXPOSITORY on antecedents.**
- **(a) Bundle multiplication rule.** Neither JP nor GJKP has a matrix-product rule for bundles. The lookup searched both sources (multiplication, two-root, parallel, bundle, concatenat-, paths between), and JP's §3.1 footnote says multi-root graphs are "not needed".
  - GJKP has the single-edge version. The proof of its Lemma 6.23 expands A·C_t·B_{s,t} into the self-avoiding concatenation B_{s,t+1} plus revisit terms; I checked this in the source.
  - GJKP Prop. 6.26 produces two-path bundle matrices B_{s′st′t}, but from entrywise products of vectors.
- **(b) Spectral calculations.** JP and GJKP do no spectral calculations: they have vector states and no singular-value maps.
- **(c) Completion to non-polynomial maps.** JP Rem. 4.16 says polynomial approximation "should apply" to Lipschitz denoisers but does not prove it. GJKP §1.3 only "expect[s]" the polynomial assumption to be inessential.
- **Expository fixes.**
  - "This paper adds … the multiplication rules of Theorem 4" reads as claiming both rules. Rule (i)'s Hermite structure parallels JP Thm 4.11 (tree diagrams are Hermite products of branch Gaussians), and rule (ii) for single edges parallels GJKP's Lemma 6.23 expansion. The narrower sentence that follows, about the bundle rule, is the accurate claim. Cite JP Thm 4.11, GJKP Lemma 6.23 and GJKP Prop. 6.26, and say that Theorem 4 adapts the first two to two-type rectangular arrays and adds the rule for bundle letters.
  - For (c), cite WZF Lemma 2.12 (v5 numbering; Lemma 2.10 in v1–v2), which GJKP §1.3 names: it reduces Lipschitz AMP to comparing tensor-network values, under ‖W‖_op < C and for maps Lipschitz in the iterates. Say what differs here: continuous maps of at most linear growth, and no operator-norm bound on the iterates.

**A4d. He, JP, GJKP and DLS rows: VERIFIED.**
- **He.** Sec. II (model), Sec. III-A (the two denoisers), (2)–(3) (reuse of Y), and "state evolution assuming Conj. 1; recovery regimes (Thm 1)" are all accurate.
- **JP.** Assump. 2.1 (Wigner), the "null model without any hidden signal" sentence (§2), Def. 4.13, Thm 4.14 (tree approximation) and Thm 4.18 (general state evolution) are accurate. **EXPOSITORY:** these numbers are v2's; in v1, Thms 4.14/4.18 are 4.16/4.21 and the statements differ. Pin arXiv:2404.07881v2 in the bibliography.
- **GJKP.** Thm 1.12 (strong cactus property, symmetric), Thm 1.6 (ΠHΠ for symmetric orthogonal H with delocalized entries), Def. 1.1 (polynomial GFOM) and Thm 1.13 (treelike AMP) are accurate. There is only v1. Optional: Thm 1.12 also assumes tightness of ‖A‖, which the cell omits.
- **DLS.** Def. 1 (SΨS with i.i.d. sign diagonal), Thm 1 ("continuously differentiable Lipschitz", in both v1 and v2), Thm 2 (adds Assump. 2, divergence-free) and the Gaussian state-evolution conclusions are accurate. Optional: the row writes S for DLS's sign matrix, while everywhere else S is the sparse noise. Write "D" or "random sign diagonal".

**A4e. WZF row: EXPOSITORY. One condition is misstated.**
- Thm 2.4 requires each u_{t+1} to be "Lipschitz in its first t arguments", i.e. in all the iterates z₁,…,z_t. The cell's "Lipschitz in the current iterate" is a weaker condition, so the cell understates WZF's hypothesis.
- The numbers Defs. 2.3/2.6/2.18/2.20 and Thms 2.4/2.8/2.21/2.22 are those of v3–v5; I checked the v5 PDF text. In v1–v2 the same items are Def. 2.3, Def. 2.5, Defs. 2.15/2.16 and Thms 2.4, 2.6, 2.17, 2.18, so the cited numbers do not match those versions.
- **Fix:** "continuous, polynomial growth, Lipschitz in the iterates (Thm 2.4)". Cite v5 or the journal version.

**A4f. LWF row: EXPOSITORY.**
- In Prop. 2.23 the genericity belongs to the signal's singular vectors (the shift Θ* = ODUᵀ with O, U of bounded Haar density), not to the maps.
- The numbering is v2's. In v1, v2's Thms 2.9/2.12 are Thms 2.6/2.9, and v2's Prop. 2.23 is Prop. 2.19. So "Thm 2.9" names the Lipschitz theorem in v1 and the polynomial one in v2.
- **Fix:** "spectral maps, for signals with generic singular vectors (Prop. 2.23)". Pin v2. Add the matrix-entry fact from A4b.

**A4g. SW row: EXPOSITORY. The wrong item is cited.**
- SW's Thm 4 gives the free cumulants of the limit (κ₁^f = 0, κ₂^f = Var f(g), κ_n^f = κ_n·E[f′(g)]^n).
- "Spectrum of a linear combination plus an independent GOE" is SW Cor. 11 (§4). The change log confirms that this wording came from the abstract.
- Minor: SW's Assump. 2 is centering only; polynomiality is imposed in Prop. 3 and Thm 4.
- **Fix:** cite "(Thm 4, Cor. 11)" in Conclusion, and "(Assump. 2, Thm 4)" in Nonlinearities.

**A4h. "This paper" row: GAP. The cell overstates Theorem 2.**
- "continuous entrywise and spectral maps of at most linear growth (Thm 2)" leaves out the centering condition and the two channel-orthogonality conditions, without which Theorem 2 says nothing. The other rows list their analogous conditions, e.g. DLS's "divergence-free".
- **Fix:** "… of at most linear growth, subject to a centering and two orthogonality conditions in the reference channels (Thm 2)".
- Optional: in "Random input", "as in He et al." understates the paper. Its signal hypothesis (W₂ convergence in probability to a compactly supported law) is weaker than He's (a.s. weak convergence plus an a.s. operator bound).

**Also checked (prose not marked new).**
- §8's statements about JP §§4 and 5.2.2 are accurate: Gaussian and Hermite limits in Thm 4.11, and two-rooted cavity diagrams in Def. 5.2.
- The statements about GJKP §§3 and 6 are accurate.
- MCHS §2 is accurate: Hadamard product and composition as graph operations (Props. 2 and 4 in v5).
- NLS is accurate: rank-one quadratic sensing compared with Gaussian sensing.

---

## B. Fidelity of the transcribed proofs

**B1. D → §§3.1–3.4: VERIFIED.** The word diff shows the text verbatim except for:
- (i) "in the finite span" in Theorem 4(i) (see A2c);
- (ii) the dropped clause "which is positive" (immaterial, since β > 0);
- (iii) the Figure 1 sentence in the w = u case (l.283), which is correct. Pairing only the upper branch gives c = 4 shared vertices (u, x and the two branch-internal vertices), of which h = 2 are isolated, so the term is O(n^{1+2−4}) = O(n^{−1});
- (iv) the Gaussian-limit induction (E1, l.296), which replaces D's one-line remark that "D1 is precisely the Hermite recurrence". It is correct and more explicit.

None of these changes is new in 18a7e72; all were already in c0056f3.

**Contraction rule for composite letters, re-derived independently: VERIFIED.**
- Leading order needs h = c−1. The isolated vertices are shared vertices, and at least one shared vertex survives, because otherwise connectedness of the letter would force the output x to vanish. So exactly one shared vertex w survives.
- **Case w = u.** Every other vertex of B lies on a simple u–x path (letter property), so a vanished vertex would force a return through u. Only concatenation remains, with coefficient √b_j.
- **Case u vanishes.** Then w lies on every u–x path. A letter has no internal separator, so w = x. The whole letter pairs, and its copy in P is attached only at x. If y ≠ x, then x is a join, and the copy is exactly P's first letter reversed, which gives the coefficient b_j/√b_i. If y = x, the copy is all of P, which gives b_j·I.
- **Partial pairing of one branch** of a bundle leaves x active, so at least two shared vertices survive and the term is O(n^{−1}).
- **A single edge g against (g∥A)*** leaves u active through A's edge, so the term is O(n^{−1}). This is the same configuration as the §4 diagonal check, with the factors in the other order.
- I also checked the coefficient bookkeeping: a(B) bijections cancel the two letter normalizations, and a(P) = a(B)·a(Q) because automorphisms act letter by letter.
- I also checked rule (i): the creation coefficient √(h+1) from (h+1)!/h!, and the removal coefficient √h from h·a(A)·√(a(P′)/(a(P)a(A))).

**B2. W §1 → §3.3: VERIFIED. Nothing the paper uses is lost.**
- The matching of the two descriptions is verbatim. I re-derived the bijection. Non-constant basis products direct color × Π_A h_{k_A}(Z_A) correspond to row-to-column words as follows:
  - a single Z_A ↔ the long factor A (length ≥ 3);
  - a color alone ↔ a single-edge letter;
  - a color with Hermites, or ≥ 2 Hermite degrees ↔ a bundle letter;
  - scalar graphs ↔ all basis products.
- Both descriptions use the same arrays with the same orthonormal basis (Theorem 4(iii)).
- W's last paragraph (tests against bounded continuous functions of S) is replaced by the bin paragraph (E2, already in c0056f3). The bin version yields joint convergence only through finite partitions of the range of S. That is exactly what §5.2 uses: "polynomial tests … within each bin of the common partition", with bin indicators in the cell algebra, and the actual S reached by step approximation and the law of large numbers. No later step uses arbitrary bounded continuous tests.

**B3. W §2 → §5.1: VERIFIED.**
- The text is verbatim, except that "No descent into a letter occurs in D2" is expanded into the intertwining argument at l.369. That argument is correct:
  - tensors of letters carry the product inner product, which is the limiting array inner product for odd length;
  - an isometry applied slotwise commutes with concatenation, and with contraction, since contraction uses only the inner product of the two adjacent letters;
  - so it intertwines the word polynomials.
- I checked the identity ∫s^{2k}dμ_n = ⟨X,[s^{2k−1}]\(X)⟩_F/(mn).

**B4. X → §§5.2–5.5 and Theorem 2: VERIFIED.**
- The text is verbatim apart from renamed references. "The scalar half of W §3" became "the scalar comparison for continuous maps", and W §3 itself is not transcribed. Its role is taken by §5.2 (regression into 𝓔) and §5.5 (closing). W §4 is omitted as intended, and no step of the paper depends on it.
- Theorem 2 moves the existence of the reference limits from hypothesis (X-statement) to conclusion (E3). §5.4's last paragraph proves it, and every r > 0 is reachable by taking e to be √r times the color of N (§6.1). The other hypotheses and quantifiers are unchanged: continuous maps of at most linear growth with v(0) = 0, conditions 1–2, positive variances through the step, fixed depth, and limits in probability.
- I traced the key steps:
  - Mirsky gives W₂ ≤ |·|, so μ_k is Cauchy.
  - The Frobenius-Lipschitz bound for singular-value maps holds via odd extension and dilation (Σ|p(λ_i)−p(μ_j)|²|⟨u_i,v_j⟩|²).
  - The letter projection of z lies in span{g,e}, and the overlap with e vanishes under condition 2, so L − [v]\(L+E) realizes a vector in 𝓗.

**B5. R → §§6.1–6.4, and §6.5: VERIFIED.**
- The text is verbatim except for the following.
  - **(i) Intro.** It attributes the estimator and risk to [Troiani, He]. "Does not use any optimality property" is accurate: §6 never invokes Bayes optimality.
  - **(ii) §6.2 additions (E4, E5).** Any bounded continuous extension with f(0) = 0 gives the same limits, because extensions agree μ-a.e. and both μ_n(X) and μ_n(R) converge to μ in W₂.
  - **(iii) R's closing fallback** ("if the last output variance vanishes …") is replaced by the positivity proof in §6.5.
- I checked §6.5 independently:
  - In the scalar channel, the posterior variance is positive at every observation.
  - In the spectral channel, FTᵀ is symmetric. For Z with i.i.d. N(0,τ/n) entries, E[‖BZᵀ−ZBᵀ‖_F²|B] = 2(mτ/n)‖B‖_F² − 2(τ/n)‖B‖_F² = 2τ(m−1)‖B‖_F²/n. In the paper's normalization (divide by mn) its conditional mean tends to 2τβp > 0 when ‖B‖_F²/(mn) → p. Bounded fourth moments make this contradict M = 0.
- I also spot-checked the R algebra:
  - (R1) via Gaussian integration by parts, with block 11 of (z−ℬ−D)^{−1} = (a − BBᵀ/b)^{−1};
  - the imaginary-part bound and the Cauchy–Schwarz uniqueness of boundary values;
  - R2 for q_z: m^{−1}Tr(ZQ₂₁) on the left; τ(1−β)g/z + τβg² = τgh on the right;
  - ∫H²dμ = (π²/12)∫ρ³ from Im∫(H−iπw)³ = 0, the vanishing cross term ∫H/s dμ, and hence eq. (1);
  - the unit change f = √p·f̂(·/√p) against He (6)–(8).

## C. End-to-end

**C1. Theorem 2: VERIFIED.**
- The chain is Theorem 4 (§3.4) → two descriptions (§3.3) → ideal transfer (§5.1) → realizations and regression (§5.2) → signal (§5.3) → completion transfer (§5.4) → induction (§5.5).
- There is no circularity: §3.3 uses §3.4, §3.4 uses neither §3.3 nor §5, and §6 uses only §5.4.

**C2. Theorem 1 and Corollary 3: VERIFIED.**
- The corrected maps are continuous, of at most linear growth, and vanish at 0 (§6.4 bounds the posterior mean; f_r is bounded).
- Condition 1 follows from E F = 0 and E[(s−C)Z] = 0. Condition 2 follows from the overlaps P, P−M and M with a = M/t.
- h_{j+1} = Φ_L(r_j) and r_j = Φ_s(h_j).
- Taking the raw shrinker as the test q gives (13). (11) and (12) follow from Theorem 2.
- Positivity is §6.5.
- The UI clause (l.107) — if |L|² is uniformly integrable, M_L(r_j) is also the limit of the expected squared error in the Gaussian reference — follows from convergence in probability plus domination. The shrinker is bounded, so the reference test risk is at most 2|L|² + 2‖f‖²_∞.
- Corollary 3 then follows as in A3.

**C3. References and notation. No dangling references or circularity; notation items are EXPOSITORY.**
- **(a) Equation-number collision, new in this commit.** The paper now has its own (2) (the PCA model) and (3) (the cubic error). But §6.4 (l.483: "(2)–(3)", "(10)", "(11)–(13)") and Table 1's He row ("(2)–(3)") cite He's equations bare. The §6 intro sentence (l.417) disambiguates only inside §6, and the table caption lists "Section, theorem and definition numbers", not equations. **Fix:** write [He,(2)–(3)] etc., and add "equation" to the caption.
- **(b) ρ has two meanings.** It is the density of μ (eq. 1) and the sparsity (eq. 2, §7.3).
- **(c) r has two meanings.** It is the rank (eq. 2) and the spectral variance r_t (Corollary 3(a)), both inside §2.4.
- **(d) Undefined or informal terms.**
  - "admissible spectral function" (Theorem 2, l.124) is undefined; say "continuous, of at most linear growth, vanishing at 0".
  - "primitive color" and "pure g words" are not defined.
  - "odd pure g words" is redundant, since row-to-column words have odd length.
- **(e) l.133.** "Sections 3–5 prove Theorem 2" includes §4, which is illustrative.

## Consolidated fixes, in priority order
1. **§4, l.356.** Restrict the closing claim to the ideal input X₂ = J_n(cg+e₂) and cite §5.1 (A1k).
2. **Table 1, "This paper".** Add the centering and orthogonality conditions (A4h).
3. **Table 1 and l.52.** Add a column for how the random matrix enters (LWF: sensing matrix multiplying the vectorized iterate) and a row for NLS. Optionally carry l.556's "sensing operator vs. direct additive observation" wording into l.52 (A4b).
4. **l.52.** Credit JP Thm 4.11, GJKP Lemma 6.23 and GJKP Prop. 6.26 as antecedents of rules (i) and (ii), and keep the novelty claim at the bundle rule. Mention WZF Lemma 2.12 next to the completion claim (A4c).
5. **Table cells.**
   - WZF: Lipschitz in all the iterates.
   - SW: cite Cor. 11 for the conclusion, and Thm 4 for polynomiality.
   - LWF: the genericity is a property of the signal.
   - Pin versions: JP v2, WZF v5 or the journal version, LWF v2. LWF's "Thm 2.9" changes meaning between v1 and v2.
   - Optional: GJKP's tightness assumption; DLS's S → D.
   
   (A4d–A4g.)
6. **Citation and notation clashes.** Use explicit [He,(n)] equation citations (C3a). Rename the normalized Hermite in §4 and the spectral dummy variable s (A1l). Fix ρ and r in §2.4/§7 (C3b–c).
7. **Wording.**
   - The reason for condition 1 at l.314 (A1b).
   - "either…or" at l.49 and l.229 (A2d).
   - "bundles" → "letters" at l.49 (A2e).
   - "removes exactly the component" at l.335 (A1f).
   - "fixed number of iterations" at l.43 (A3d).
   - Define M_{X₂} at l.356 (A1l).
   - State the He-hypothesis check and the reliance on He's Theorem 1 in Corollary 3(b) (A3d).
