# Lean statement-fidelity audit R3: frozen 3ac5edf (rungs 5–9)

**Auditor:** Claude Opus 5.5 (`claude-opus-5-5`), run as a subagent. The harness set reasoning effort to 15; it was not raised.

**Context seen:**
- the coordinator's task prompt, which names the questions and suggested test cases;
- copies of the user's messages to the coordinator (the ladder table, "1-4, we'll assess then on 5", "do what you can in parallel", "run 6 and 7 in parallel", "8 and 9 ... add those");
- the global CLAUDE.md and the memory index;
- `paper/main.tex` §2.4 (lines 138–165), §3.1 (172–212), Theorem 4 (214–230), §3.4 proof (260–289), §6.4 (474–484), §6.5 (486–499), and the proof of Corollary 3(b) (520–532);
- R1 in part (findings 1–9) and R2 in full;
- frozen files in full: `Classify`, `Decomposition`, `Entrywise`, `PosteriorMean`, `SpectralPositivity`, `Criterion`, `Basic`, `TwoTerminal`, `Letters`, `Restricted` and `Overlap`. I did not open `Compose`, `Recovery`, `Correction` or `PCAAlgebra`;
- `STATUS.md` line 66, which records that 3ac5edf compiles in CI run 51513071094 with 10 `sorry`. So `FactorEmb.headNil` and `firstEmb`'s `[]` branch typecheck. I take that from the log; I did not run a build.

This is **not a blind review**.

**Method:** I checked everything by hand, with no Lean toolchain and no Python. Every truth verdict comes from a hand proof, sketched below where it matters.

## Summary

- **No WRONG (false) statement found.** All 11 audited statements and definitions are true as stated.
- **One WEAKER:** G2c `decomposition_unique` (finding 3). It gives only that the letters are pairwise isomorphic. It does not say that the given isomorphism `e` restricts letter by letter, which is what the paper uses ("an automorphism of a word acts separately on each letter"). When `e` is an automorphism, its conclusion is trivially true.
- **G3b and G3b′ are exactly R2's proposal**, now packaged as `IsConcatenation` / `IsCancellation`. They match the paper's classification.
- **G4 and G4′ are true and faithful.** The scalar-graph model is correct. A may have even length, which generalizes the paper. The empty scalar graph is not covered, a trivial case.
- **P1 is stronger than the paper** (finite first moment instead of finite variance). It stays true, and by my hand proof it would hold with no moment assumption at all.
- **P2a and P2b are faithful.** The identity `E‖BZᵀ−ZBᵀ‖_F² = 2v(m−1)‖B‖_F²` checks by hand and matches the paper after dividing by `m` with `v = τ/n`.
- **C3 is faithful and true.** `hu` is necessary.

## Findings

### 1. G3b `Overlap.unique_survivor`: true; FAITHFUL; identical to R2's proposal

**Comparison with R2.** `IsConcatenation O` is R2's first disjunct verbatim. `IsCancellation O cB cP` is R2's second disjunct verbatim: the same `φ : B.G ≃g L.G`, `φ B.t = L.s`, `φ B.s = L.t`, colour transport through `firstEmb`, and `σ = some ∘ firstEmb ∘ φ`. The hypotheses (`hB`, `hL`, `hLs`, `h1`) also match.

**Truth.** I re-derived R2's proof in Lean's encoding. Let `x = B.s`, `u = B.t`, and let `w` be the unique survivor.

**Case `w = u`.**
1. `x` is unshared: a shared `x` always survives, because `Disappears` requires `v ≠ B.s`.
2. Suppose some other shared `v` exists. It disappears.
3. G1 puts `v` on a simple `x–u` path, and the prefix from `v` back to `x` avoids `u`.
4. Every shared vertex on that prefix disappears, so its B-neighbours are shared (`PairedB` needs `σ b` to be defined). By induction `x` is shared, a contradiction.
5. So `dom σ = {u}`: concatenation.

**Case `w ≠ u`.** Then `u` disappears.
1. If `x` were unshared, every walk `u → x` would leave the shared set through a shared vertex with an unpaired edge. That vertex is `w`, so `w` would be an internal separator of B, contradicting `IsLetter.not_separates`. So `x` is shared, and `w = x`.
2. Propagating along simple `u → x` paths makes `σ` total, with every B-edge paired by colour.
3. Every P-edge at `σ(v)`, `v ≠ x`, is paired, so `σB ∖ σx` is closed under P-adjacency.
4. `P.t ∉ σ(B ∖ x)`, because disappearing vertices avoid `P.t`.
5. If `σx = P.t`, every simple `P.s–P.t` path stays inside `σB`. So `σB = P`, and then `Ls = []`: otherwise B would be isomorphic to a word with a join, contradicting G1.
6. Otherwise `σx` is an internal separator of P, hence a join `j_k` (G2). `σB ∖ σx` is the connected component of `P ∖ j_k` containing `P.s`, i.e. letters 1..k minus `j_k`.
7. If `k ≥ 2`, `σ⁻¹ j_1` would be an internal separator of B. So `k = 1` and `σ = inl ∘ φ` onto the first letter.

The B = K2 cases check too:
- `x` unshared gives concatenation.
- `x` shared with `u` disappearing forces `deg_P(P.s) = 1`. That excludes a restricted bundle first letter, which has at least two distinct edges at its terminal, so `L = K2`, and the overlap is a cancellation with φ swapping the terminals.

**Exactly the paper's classification?** Yes:
- "Shared at the join alone" is `IsConcatenation`.
- "Whole and paired onto P's first letter, reversed" is `IsCancellation`.
- "P = B*Q" is the existence of φ with colours. `Ls = []` is `Q = ∅` (x coincides with y).

Types are omitted, but this is harmless. In a connected bipartite graph a terminal-matching isomorphism automatically respects types.

**What the paper uses that G3b and G3b′ do not give:**
- that a cancellation overlap exists when `L ≅ B*` (immediate: take `σ = some ∘ firstEmb ∘ φ`, which is injective and sends `u ↦ P.s`; it is not stated);
- the count of exactly `a(B)` cancellation overlaps;
- the step from "exactly one survivor" to the leading order `h = c − 1`, the counting bound and the coefficients. All of these are out of scope, as planned.

**Fix:** none required. Optionally add the one-line existence lemma `L ≅ B*` (coloured) → some `O` with `IsCancellation O`.

### 2. G3b′ `concatenation_unique_survivor` and `cancellation_unique_survivor`: true; FAITHFUL

**Concatenation.**
- `u` is shared.
- B has an edge at `u` (K2, or a bundle), and its other end is unshared. So `PairedB` fails and `u` survives.
- No other vertex is shared.

Only `hB` is used, and P is arbitrary. That is correct.

**Cancellation.** `σ = firstEmb ∘ φ` is total.
- `x` survives (it is `B.s`).
- For `v ≠ x`, `φ v ≠ L.t`, so `σ v ≠ P.t`. When `Ls = []`, `P.t = L.t`. When `Ls ≠ []`, `σ v` is an `inl` and `P.t` is an `inr`.
- B-edges at `v` map to P-edges with matching colours (hypothesis).
- The P-neighbours of `inl y` with `y ≠ L.t` come only from L's edges: the right part's image meets the `inl` side only at `inl L.t`. They pull back through φ.

So every `v ≠ x` disappears, and the unique survivor is `x`.

### 3. G2c `decomposition_unique`: true; WEAKER than the paper's use

**Truth for the unrestricted `IsLetter` class.**
- **Length and joins.** `e` preserves terminals and the property "internal separator". By G2 the internal separators are exactly the joins, so both decompositions have the same number of joins, and hence the same length.
- **Order.** The joins are linearly ordered (`j < j'` iff `j` separates `s` from `j'`). This order is invariant under isomorphism, so `e` sends the k-th join to the k-th join.
- **Letters.** Letter k is exactly the set of edges on simple paths between consecutive cut points. Every edge of the letter lies on such a path (G1). Conversely, a simple path between consecutive joins cannot leave and re-enter through a join. Letters have no isolated vertices, since the vertex types are built from `Bool` by `⊕` and subtypes, and every vertex is on an edge. Edges never merge in `series` (R1 finding 2). So `e` restricts to a terminal-preserving isomorphism `L_k ≅ L'_k`.

**Degenerate letters do not break it.**
- `parallel K2 K2` is isomorphic to `K2`, and both are letters. The conclusion is only up to isomorphism, so this is fine.
- Nested or flattened bundles are still letters with no internal separator, so no letter is isomorphic to a word of length 2 or more.

Unrestricted letters suffice.

**Why it is weaker.** The conclusion is `Nonempty (TTG.Iso L L') ∧ Forall₂ (Nonempty ∘ Iso) Ls Ls'`, which forgets `e`.
- The paper's uses are "Cutting there recovers the letters" and, above all, "an automorphism of a word acts separately on each letter", which gives `a(word) = ∏ a(letters)`. Both are statements about `e` itself.
- With `e` an automorphism, G2c's conclusion (`L ≅ L`, …) holds trivially.
- The statement does capture "the letter sequence is an isomorphism invariant", which is a corollary of the paper's sentences.
- It does not capture the cut description: the letters equal the edges between successive cuts.

**Minimal fix:** state compatibility for the first letter plus the tail, which iterates by induction:

```lean
theorem decomposition_compatible ... (e : TTG.Iso (seriesList L (M :: Ms)) (seriesList L' (M' :: Ms'))) :
  ∃ ψ : TTG.Iso L L', ∃ χ : TTG.Iso (seriesList M Ms) (seriesList M' Ms'),
    (∀ v, e.φ (Sum.inl v) = Sum.inl (ψ.φ v)) ∧
    (∀ v, e.φ (seriesRight _ _ v) = seriesRight _ _ (χ.φ v))
```

Add the `[] / []` and mixed-length cases, which are excluded by the join count. Colours then pass to the restrictions automatically when `e` preserves them. Alternatively, record G2c in the status table as "letter sequence invariant up to isomorphism; letterwise action of a given isomorphism not stated".

### 4. Scalar-graph model (`parallelList F Fs`, `IsFactorR`, `hK2`, `FactorEmb`, `OverlapE`): FAITHFUL (empty scalar graph omitted)

**The scalar graph.** The paper's scalar graph is a parallel collection of long scalar factors (row→column words of length ≥ 3, hence odd) with at most one extra edge. In Lean:
- `IsFactorR` is K2 or a restricted word of odd length ≥ 3;
- `Pairwise (X = K2 → Y ≠ K2)` says at most one K2 (R2 finding 2);
- a factor word of length ≥ 3 has no s–t edge, so no edges merge in `parallel`;
- the singleton case (`Fs = []`) is included. The empty product is not, and the docstring says so.

**`FactorEmb`.** It reaches every position:
- `headCons` gives `inl` for the head of a list of two or more;
- `tail` composes `parallelRight`, which maps the right part's terminals to F's;
- `headNil` covers the last factor, where `parallelList G [] ≡ G`. This is definitional, and CI elaboration confirms it typechecks.

`e` is injective, because factors have distinct terminals.

**`OverlapE`.** It is a partial injection with both terminals shared. Injectivity forces internal vertices of A to go to internal vertices of Q, matching "A's internal indices avoid i, j". Types are omitted, so it is a superset of the paper's patterns, which is harmless for ∀-statements.

**Maximal erasure** (every eligible edge paired) loses nothing, by the argument of R2 finding 6:
- A has no s–t edge, so any kept shared edge has an internal shared endpoint. That endpoint cannot disappear, so `h < r`.
- So the equality patterns are maximal-erasure.

**`Disappears`.** It requires an internal vertex, sharing, all A-edges at `v` paired, and all Q-edges at `σv` paired. This matches "isolated after erasure".

**The long factor A.** `IsWordR A n` with `3 ≤ n` is a restricted word, as the paper's long scalar factor is (its letters are §3.1 letters). Lean allows even `n`, which generalizes the paper's types-forced oddness, and G4 stays true. `n ≥ 2` is what the proof needs: with `n = 1`, A can be a bundle `W₁ ∥ W₂` whose interior is disconnected, and G4 fails.

**Fix (docstring):** mention that `n` need not be odd.

### 5. G4 `OverlapE.creation_or_removal`: true; FAITHFUL

**Proof.** Suppose some internal vertex of A is shared.
1. **A's interior is connected.** Deleting the terminals of A (n ≥ 2 letters) leaves a connected graph. Interior letters stay whole, and each vertex of the first or last letter reaches its join along the tail of a simple terminal path.
2. **Every vertex is shared.** Disappearance propagates sharedness to neighbours, so all of `A°` is shared and disappears. A has no s–t edge, so every A-edge has an internal endpoint and is paired. So `σ` is total and maps edges to edges with colours.
3. **The image is a whole interior.** Every Q-edge at `σ(A°)` is paired, so it is the image of an A-edge. Hence `σ(A°)` is connected and closed under adjacency in `Q°`: it is a connected component of `Q°`.
4. **The components of `Q°`** are exactly the interiors of the long factors. Each is connected by step 1, since restricted factor words have length ≥ 3. K2 has no interior, and distinct factors' interiors are disjoint and non-adjacent.
5. **So `σ(A°) = X°`** for one factor X. Every edge of X meets `X°` (X has no s–t edge) and is paired, so `σ` is a bijection on vertices and on edges, with terminals fixed and colours matched. Setting `φ = e⁻¹ ∘ σ` gives `IsRemoval`.

**The suggested tests.**

| Test | Outcome |
|---|---|
| Q has a factor equal to A | removal (with matching colours) |
| Q has a factor strictly containing a copy of A's shape, e.g. `X = (K2 ∥ W)·K2·K2` with A = K2·K2·K2 mapped onto the K2 branch | `σ(j₁)` has unpaired Q-edges into `W°`, so the hypothesis fails; no counterexample |
| A shares only terminals | creation (the hypothesis is vacuous) |
| Q = K2 alone | Q has no internal vertex, so injectivity forbids internal sharing: creation |
| colours differ | a shared vertex cannot disappear, so only creation is possible |

**Unused hypothesis.** `hK2` is not needed for truth. Merged K2s would not touch any internal vertex. It is harmless.

**What the paper uses that G4 and G4′ do not give:**
- the count of removal overlaps, `h_A · a(A)` (copies × automorphisms);
- the normalization ratios, i.e. the coefficients `√(h_A+1)` and `√h_A`;
- the direct cell-function case;
- the empty scalar graph;
- the counting bound that makes `h = r` the leading-order condition.

### 6. G4′ `OverlapE.removal_disappears`: true; FAITHFUL

For internal `v`, `σ v = e(φ v)`.
- **A-edges.** These map to Q-edges through the isomorphism φ and the homomorphism `e`, with colours by hypothesis. So `PairedA` holds.
- **Q-edges.** An interior vertex of a factor has Q-neighbours only inside that factor. The other parts' images meet it only at the shared terminals (`inl F.s`, `inl F.t`, or `inr` of their own interiors). Each such neighbour pulls back through `e` and φ to an A-neighbour, with colours. So `PairedQ` holds.

`hA` and `hn` are unused, which is harmless. For creation the statement is vacuous, as the docstring says.

### 7. `posteriorMean` definition: FAITHFUL (the canonical continuous version)

With `Y = s + √h Z`, the likelihood is `(2πh)^{-1/2} exp(−(y−s)²/(2h))`. Bayes' formula gives `E[s | Y = y]` as the stated ratio, and the constant cancels.

Integrability:
- The integrand `s·exp(·)` is bounded in `s`, so it is Bochner-integrable for any probability measure. The integral is never silently 0.
- The denominator is strictly positive.

This is one version of the conditional expectation, the continuous one, which is the F the paper means.

**Not stated:** that `posteriorMean μ h (s+√h Z)` is a version of `E[s | Y]`. The paper's next sentence uses exactly this ("Centering and posterior orthogonality give `E F(R_s)=0`, `E[F R_s]=p_s`, `E[F s]=E[F²]=p_s−M_s(h)`"). If those identities are ever formalized, they need this bridge.

### 8. P1 `posteriorMean_regular`: true; STRONGER than the paper (weaker hypothesis); FAITHFUL in conclusion

**Proof with a finite first moment,** following the paper. Choose A with `c = μ[−A,A] > 0`. Then:
- the denominator is at least `c·exp(−(|y|+A)²/2h)`;
- the region `|s| ≤ 2|y|+A` contributes at most `2|y|+A` to the ratio;
- on `|s| > 2|y|+A`, `|y−s| > |y|+A`, so this region contributes at most `E|s|/c`.

So `|F(y)| ≤ K(1+|y|)` with `K = max(2, A + E|s|/c)`. Continuity follows by dominated convergence, with dominating functions `|s|` and `1`, plus the positive denominator.

**The conclusion** "continuous and `|F(y)| ≤ K(1+|y|)`" is exactly "continuous with at most linear growth".

**Remark (inference from a hand proof).** `hμ` can be dropped.
- **Linear growth.** On the tail, write `|s| − |y| = |y|+A+δ`. The tail ratio is at most `(1/c)·sup_δ (2|y|+A+δ)·e^{−δ(2|y|+2A+δ)/2h} ≤ (2|y|+A+√h)/c`.
- **Continuity.** On a compact set of `y`, `|s|·e^{−(y−s)²/2h}` is bounded uniformly in `s`, which gives a dominating function.

The current statement is true either way. Dropping `hμ` would be optional, and stronger again than the paper.

**What the paper uses that P1 does not give:** the identification with the conditional expectation (finding 7) and the orthogonality identities. It also uses `F(R_s) ∈ L²`, which follows from linear growth plus a finite second moment; the finite-variance assumption is needed there, not in P1.

### 9. P2a `commutator_bound`: true; FAITHFUL

**`K` is a faithful stand-in for `‖T‖_op`.** `hK` says `‖Tx‖² ≤ K²‖x‖²` for `x ∈ ℝⁿ` and `T` of size m×n. That is exactly `‖T‖_op ≤ K` when `K ≥ 0`.

**Proof.**
1. By `hFT`, `BTᵀ − TBᵀ = (B−F)Tᵀ − T(B−F)ᵀ`.
2. Row `i` of `XTᵀ` is `T xᵢ`, so `‖XTᵀ‖_F² = Σᵢ‖T xᵢ‖² ≤ K²‖X‖_F²`.
3. `TXᵀ = (XTᵀ)ᵀ` has the same Frobenius norm.
4. The triangle inequality gives `2K‖B−F‖_F`.

**`hK0` is necessary.** If `K < 0` and `n > 0`, `hK` forces `T = 0`, and the conclusion fails whenever `B ≠ F`.

**What the paper uses that P2a does not give:**
- that a spectral estimate satisfies `FTᵀ = TFᵀ` (it shares T's singular vectors; here it is a hypothesis);
- `‖T‖_op = O_P(1)`;
- `M = 0 ⇒ ‖B−F‖_F/√m → 0`;
- the uniform fourth-moment bound that turns convergence in probability into convergence of second moments.

### 10. P2b `commutator_second_moment`: true; FAITHFUL; identity checked by hand

**Hand check.** Let `C = BZᵀ`, so `C_ik = Σ_j B_ij Z_kj`. The Frobenius norm of `C − Cᵀ` has a zero diagonal.

For `i ≠ k`, `C_ik − C_ki = Σ_j (B_ij Z_kj − B_kj Z_ij)`. Using `hcov`:
- the squared terms give `v(‖B_{i·}‖² + ‖B_{k·}‖²)`;
- the cross terms vanish, because `E[Z_kj Z_ij'] = 0` when `k ≠ i`.

Summing over ordered pairs `i ≠ k` gives `v·2(m−1)‖B‖_F²`.

**Comparison with the paper.** The paper's "its square" is `‖BZᵀ−ZBᵀ‖_F²/m`. With `v = τ/n` this is `2τ(m−1)/n·‖B‖_F²/m`, which matches. The degenerate cases `m = 0` and `n = 0` give 0 on both sides.

**Integrability.** `hZ` (`MemLp 2`) makes every product `Z·Z` integrable, so `hcov` and the left side are genuine integrals.

**Hypotheses.** Only raw second moments are used, which is weaker than independence or Gaussianity. That is a correct generalization. The docstring's word "uncorrelated" is slightly loose: `hcov` is raw orthogonality, which equals uncorrelatedness for centred entries.

**What the paper uses that P2b does not give:**
- "given B": B is random but independent of Z, which Fubini reduces to the deterministic-B statement here (not stated);
- `(m−1)/n → β` and `‖B‖_F²/m → p`.

**Fix (docstring):** replace "uncorrelated" with "with `E[Z_ij Z_kl] = v·δ`".

### 11. C3 `sequential_recovery_iff`: true; FAITHFUL

**`ε < U` versus the paper's `U > ε`.** These are the same set.

**ENNReal limsup.** `ENNReal` is a complete lattice, so the iterated `limsup` is well defined. For values in [0,1], `limsup = 0` is the same as convergence to 0. Measurability is not required: `TendstoInMeasure` and `P` work on outer measure.

**(←)** If `u_t → 0`, then for t large `u_t < ε/2`. So `{ε < U} ⊆ {|U−u_t| ≥ ε/2}`, whose probability tends to 0 by `hconv`. The inner limsup is eventually 0.

**(→)** Suppose not. Since `u_t ≥ 0`, there is `δ > 0` with `u_t ≥ δ` infinitely often. Take `ε = δ/2`. Then `{ε < U} ⊇ {|U−u_t| < δ/2}`, whose probability tends to 1. The inner limit is 1 infinitely often, so the outer limsup is at least 1.

This is the paper's argument, with `2ε`.

**`hu` is necessary.** With `u ≡ −1`, the criterion holds but `u_t` does not tend to 0. The paper's `u_t` is a maximum of variances, so it is nonnegative.

**The common Ω.** All `n` live on one Ω. The paper's probability spaces depend on `n`, but the limits are deterministic, so only the laws of `U_{n,t}` matter, and a product space realizes them. This is harmless.

**What the paper uses that C3 does not give:**
- part (a), the convergence `hconv` itself;
- the identification `u_t = max{r_t/p_s, h_{t+1}/p}`;
- that `u_t → 0` iff `(r_t, h_t) → (0, 0)` (an index shift);
- He et al.'s Theorem 1.

## Recommended actions

1. **G2c:** strengthen the conclusion to letterwise compatibility of `e` (finding 3). Alternatively, label it in the status table as "isomorphism invariance of the letter sequence; letterwise action of a given isomorphism (automorphism counts) not stated".
2. **Docstrings:**
   - `Entrywise`: A's length need not be odd, and `hK2` is unused.
   - `SpectralPositivity`: replace "uncorrelated" with "raw second moments `v·δ`".
   - `PosteriorMean`: the formula is the continuous version of the conditional mean, and its identification with `E[s | Y]` is not formalized.
3. **Optional:**
   - the existence lemma for cancellation overlaps (finding 1);
   - dropping `hμ` from P1 (finding 8);
   - covering the empty scalar graph in G4 (trivial).
