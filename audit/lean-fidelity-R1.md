# Lean statement-fidelity audit R1: frozen pilot 3c38cbd

**Auditor:** Claude Opus 5.5 (`claude-opus-5-5`), run as a subagent. The harness set reasoning effort to 15; it was not raised.
**Context seen:** the coordinator's task prompt, which includes its framing of G1/G2, C1, C2 and the questions to ask. Copies of the user's messages to the coordinator ("tag and release v1.0.0", the pasted site-blurb review, "what here is lean-able?", "do 1 now, for the release", "try to get something that isn't shallow"). The global CLAUDE.md and the memory index. `paper/main.tex` §2.1–2.4, §3.1, §3.4 ("Graph structure") and §6.3–7.3. All six frozen Lean files. A grep of `lean-plan.md` for G1, G2, C1 and C2. So this is **not a blind review**: I knew the intended claims before reading the Lean.
**Method:** I checked by hand. No Lean toolchain is installed, so I did not check that the files compile; I assume they elaborate with `sorry`. Every truth verdict below comes from a hand proof or a hand counterexample search, not from Lean.

## Summary

- **All ten theorem statements are true as stated.** None is vacuous. None is trivially true because of a hypothesis.
- **The definitions build the intended graphs** whenever terminals are distinct, which holds for every letter and word.
- **G2 is weaker than both the paper and `lean-plan.md`** (finding 9). It proves that the joins are intrinsic. It does not prove that the letters are recovered from the joins, which is the uniqueness the paper uses for automorphism counts.
- **The larger Lean classes are a sound generalization for G1/G2.** For the planned bundle-level claims (G3/G4) they are not: there, factor decomposition is not unique (finding 5).
- **C1 and C2 match the paper exactly.** Some C2c hypotheses are unnecessary but harmless.

## Findings

### 1. `TTG`, `imageGraph`, `K2`: FAITHFUL

`imageGraph f G = fromRel (∃ a b, G.Adj a b ∧ f a = x ∧ f b = y)`. This gives the symmetrized image with loops removed, as the docstring says. `K2` is `⊤` on `Bool`, with terminals `false` and `true`: one edge.

One caveat: `TTG` is a concrete structure, and the paper identifies graphs up to isomorphism that preserves terminals, types and colors. That matters in finding 5.

### 2. `series`, `seriesRight`: FAITHFUL

`seriesRight A B` sends `B.s ↦ inl A.t` and every other `v ↦ inr ⟨v, _⟩`.

- **The map is injective.** `inl A.t` is not in the range of `inr`, and `inr` of a subtype is injective. So B's edges are copied exactly.
- **A-edges and B-edges never coincide.** A shared edge would need both endpoints equal to `inl A.t`, which would be a loop. So the composite's edge set is the disjoint union of the two parts' edges, and only `A.t ~ B.s` is identified, as in the paper's "path in letters … with all other vertices separate".
- **Terminals.** `s = inl A.s` and `t = seriesRight A B B.t`. These are distinct when `A.s ≠ A.t` and `B.s ≠ B.t`.

Degenerate cases:

- If `B.s = B.t`, then `t = inl A.t`.
- If `A.s = A.t`, then `s` is the join.

Neither case arises for letters or words, by G1.

### 3. `parallel`, `parallelRight`: FAITHFUL (when terminals are distinct)

Only `B.s ~ A.s` and `B.t ~ A.t` are identified, and interiors stay disjoint. This matches "sharing exactly their terminals".

Two degenerate behaviours, both harmless for G1/G2:

- **Parallel edges merge.** `parallel K2 K2` is literally `K2`. The docstring says so.
- **Loops are deleted if `A.s = A.t`.** Then `parallelRight` is not injective and a B-edge from `B.s` to `B.t` becomes a loop, which is removed. This cannot occur for factors, which have distinct terminals.

The paper avoids the first case by allowing at most one single-edge factor, and Lean omits that constraint (see finding 5).

### 4. `seriesList`, `parallelList`, `joins`: FAITHFUL

`joins L (M :: rest)` is `{inl L.t}` together with the `seriesRight` image of the joins of `M :: rest`. These images are internal, so they never hit `(seriesList M rest).s`.

- **Length 1** (`Ls = []`): the join set is `∅`.
- **Length 2** (`Ls = [M]`): it is `{inl L.t}`.
- **In general**, it has one element per consecutive pair of letters, as intended.

Right association does not matter up to isomorphism.

### 5. `IsLetter` / `IsFactor` / `IsWord`: FAITHFUL as a generalization for G1/G2; docstring overclaims; too large for G3/G4

**The generalization holds.** The Lean classes drop types, colors, odd length ≥ 3 and the "at most one single edge" rule. Every paper construction (bundle of ≥ 2 factors, factor = edge or word, word = nonempty series of letters) is one of the Lean constructors. Unordered bundles and reversed factors are only isomorphic, not equal, to some Lean term.

**The docstring overclaims.** It says "every letter or word of the paper is an `IsLetter` or `IsWord` here". That is literally false: `IsLetter` is a predicate on concrete structures and is not closed under isomorphism. For example, a `TTG` on `Fin 2` with one edge is not `IsLetter`. The accurate statement is "isomorphic to an `IsLetter`". G1/G2 are invariant under isomorphism, so the conclusions still transfer, but the transfer step is unstated.

**The larger class keeps G1/G2 true.** See findings 7–9. Neither proof uses the omitted constraints.

**The larger class is not harmless for the rest of the paragraph.** In it, factor decomposition is not unique:

- `parallel K2 K2 = K2`.
- A factor may be a one-letter word that is itself a bundle, so nested bundles flatten: `F ∥ (G ∥ H)` has the same graph as `F ∥ G ∥ H`.
- `K2` is a factor in two ways (`edge`, and `word` of `seriesList K2 []`).

The paper's G3/G4-level claims fail on these Lean objects:

- "deleting the terminals of a long scalar factor leaves a nonempty connected graph" needs length ≥ 2; a one-letter bundle word disconnects;
- "long factors are recovered as the internal components";
- "the optional direct edge is intrinsic".

So the docstring's sentence "None of these is used by the structural facts below" is true only for G1/G2.

**Fix:**
- Reword the docstring to "every letter/word of the paper is isomorphic to one here; G1/G2 are invariant under isomorphism".
- Optionally add `TTG.Iso` (a `SimpleGraph.Iso` sending `s ↦ s'` and `t ↦ t'`) and close the predicates under it.
- Before G3/G4: restore word length ≥ 2 for non-edge factors and at most one `K2` factor, or prove those claims only for a restricted subclass.

### 6. `IsInternal`, `Separates`, `EdgesOnPaths`: FAITHFUL

- **`Separates`** quantifies over all walks. This is equivalent to quantifying over all paths, because every walk contains a path with a smaller support (`Walk.toPath`). It is vacuously true when `s` and `t` are not reachable, but they are always reachable for letters and words.
- **`EdgesOnPaths`** is exactly "lies on some simple terminal-to-terminal path".
- **`IsInternal`** means "not a terminal", as in the paper.

### 7. G1 for letters (`IsLetter.structure`): FAITHFUL, true

Proof by mutual induction:

- **`s ≠ t`.** Factors have distinct terminals, so the two `inl` terminals differ.
- **Edges lie on paths.** A path inside one factor maps injectively into the bundle, because `parallelRight` is injective when `A.s ≠ A.t` and `B.s ≠ B.t`.
- **No internal separator.** An internal vertex lies in the interior of exactly one side, and the other side (≥ 1 factor, which is reachable) gives a walk avoiding it. This is the paper's "using a different branch".

The `≥ 2 factors` requirement (`F`, `G :: Fs`) is essential and is present.

Degenerate cases:
- `K2`: no internal vertex.
- `K2 ∥ K2`: also no internal vertex.

Reachability is not stated, but it follows from `EdgesOnPaths` because every letter has an edge.

### 8. G1 for words (`IsWord.structure`): FAITHFUL, true

- **Distinct terminals.** `s = inl L.s`, and `t` is either `inr _` or, when `Ls = []`, `L.t ≠ L.s`.
- **Simple paths.** Concatenate simple paths of the successive letters. Letters meet only at consecutive joins, so the concatenation is simple.
- **Reachability** is redundant given `EdgesOnPaths` plus an edge, but harmless.

### 9. G2 (`separating_iff_join`): true; WEAKER-THAN-PAPER (and weaker than `lean-plan.md` G2)

**Truth, forward direction (join ⇒ internal separator).** A join is internal because terminals are distinct (finding 8). It separates: after its last visit to the join, a walk stays inside the right-hand part and runs from that part's `s` to `t`. The same argument applies to inner joins.

**Truth, reverse direction (internal separator ⇒ join).** A non-join internal vertex lies in the interior of exactly one letter. G1 gives a detour inside that letter, and concatenating with walks through the other letters avoids the vertex.

The hypotheses `hL` and `hLs` are needed. Without them the statement is false: take `L = series K2 K2`, `Ls = []`. Degenerate cases (`Ls = []`; `L = M = K2`) check out.

**What the paper says and Lean does not give.** §3.4 continues:

> Their order is intrinsic, as seen along any simple terminal-to-terminal path. Cutting there recovers the letters, since the part between successive cuts consists of all edges on those segments.

`lean-plan.md` G2 also lists "cutting at them recovers the letters (so a word's letter sequence is intrinsic and reversal-compatible)". This is what supports "an automorphism of a word acts separately on each letter".

- **What G2 gives:** an isomorphism of words maps the join set to the join set, since both predicates are invariant under isomorphism.
- **What it does not give:**
  - the order of the joins;
  - that letter `i`'s edge set equals the set of edges on simple paths between consecutive joins;
  - hence uniqueness of the letter sequence.

None of this follows formally from G1 + G2 without new work. The work is moderate: a simple path between consecutive joins cannot leave the letter, and G1 puts every letter edge on such a path.

These recovery claims stay **true in the larger Lean class**. Word-level recovery needs only G1, so finding 5's non-uniqueness affects bundles, not words.

**Minimal fix:** add a G2b. The cheapest form recurses on `series`. For `A` a letter, `B` a word, `j = inl A.t`:

```lean
-- (i) the first join is the internal separator closest to s
∀ v, IsInternal (series A B) v → Separates (series A B) v →
  v = j ∨ ∀ p : (series A B).G.Walk (series A B).s v, j ∈ p.support
-- (ii) cutting at j recovers A
e ∈ (series A B).G.edgeSet ∧ (∃ p : (series A B).G.Walk (series A B).s j, p.IsPath ∧ e ∈ p.edges)
  ↔ e ∈ (imageGraph Sum.inl A.G).edgeSet
```

The stronger, invariant form uses `TTG.Iso`: if `seriesList L Ls ≃ seriesList L' Ls'` with all parts letters, then `Ls.length = Ls'.length` and corresponding letters are isomorphic. Either form is the non-shallow content the paper relies on. Without it, the pilot's G2 covers the "joins are intrinsic" sentence but not "cutting recovers the letters".

### 10. Coverage of the rest of the "Graph structure" paragraph: not formalized (expected G3/G4)

None of the following has a Lean statement:

- a long scalar factor's interior is nonempty and connected;
- bundle factors are recovered as internal components with their terminal incidences;
- the direct edge is intrinsic;
- automorphisms act letterwise;
- `a(bundle) = ∏ a(factor) · ∏ multiplicity!`;
- reversal preserves the counts.

As finding 5 shows, the first three require restoring the omitted length and single-edge constraints. The automorphism count also needs colors, because automorphisms preserve colors.

**For the Lean status table:** the Theorem 4 row "partial (G1–G4)" should currently read "G1 and the separation half of G2".

### 11. C1a (`risk_lt_variance`): FAITHFUL, true

The hypotheses are the paper's reference data: `x ⟂ z`, `‖x‖² = P`, `‖z‖² = t`, `‖F‖² = P − M`, `⟪F, x+z⟫ = P`.

Proof:
- Cauchy–Schwarz gives `P² ≤ (P−M)(P+t)`.
- Hence `M(P+t) ≤ Pt`.
- `P + t > 0` because `P = ‖x‖² ≥ 0` and `t > 0`, so `M ≤ Pt/(P+t) < t`.

**Degenerate case:** `P = 0` gives `0 ≤ −Mt`, so `M ≤ 0 < t`.

The signal-overlap hypothesis is correctly not needed. Working in an arbitrary real inner product space covers both the scalar channel (`L²` expectation) and the spectral channel (the limiting normalized Frobenius pairing).

### 12. C1b (`corrected_output`): FAITHFUL, true

The hypotheses match the paper's list: squared norm and signal overlap `P − M`, input overlap `P`. The noise overlap `M` is derived from them rather than assumed (`⟪F,z⟫ = P − (P−M)`), which is fine.

The conclusion is exactly the paper's, with `a = M/t`: zero noise overlap, and squared error `‖x − Fc‖² = tM/(t−M)`. Hand check:

- `x − Fc = (x − F + a z)/(1 − a)`.
- `‖x − F‖² = M` and `⟪x − F, z⟫ = −M`.
- So `‖x − F + a z‖² = M − M²/t`.
- Dividing by `(1−a)² = ((t−M)/t)²` gives `tM/(t−M)`.

The Lean `(1−a)⁻¹` is safe because C1a gives `M < t`. **Degenerate case:** `P = 0` forces `M = 0` and `F = 0`, and both sides are `0`.

**What the paper uses that C1b does not give:** "Scalar corrected errors are centered". This is the `E e = 0` in condition 1 of Theorem 2, and it is trivial by linearity. Also not stated: `a = M/t` is the unique coefficient that gives zero noise overlap. That is not needed, because §2.2 defines `a`.

**Optional fix:** add a continuous linear functional `ℓ` with `ℓ x = ℓ z = ℓ F = 0` and conclude `ℓ (x − Fc) = 0`.

### 13. `dL`, `gammaLoc`: FAITHFUL

`dL β γ = γ(1 + β − βγ)` is He et al. (53) as the paper recalls it. `gammaLoc` matches (54) and the display in §7.3 character for character. Both are recalled from He et al., not derived, as the file header says.

### 14. C2a (`one_sub_dL`): FAITHFUL, true

`1 − γ − βγ + βγ² = (1 − γ)(1 − βγ)`.

### 15. C2b (`dL_mem_Ioo`): FAITHFUL, true

- `dL = γ(1 + β(1 − γ)) > 0`.
- `1 − dL = (1 − γ)(1 − βγ) > 0` because `βγ < 1`.

The ranges match Corollary 3(b) (`0 < γ < 1`, `β ∈ (0,1]`). The paper's `0 ≤ d_s = ρ < 1` is trivial and correctly omitted.

### 16. C2c (`D_eq_one_iff`): FAITHFUL, true; three hypotheses unnecessary

**The algebra.** `dL + ρ = 1` is equivalent to `βγ² − (1+β)γ + (1−ρ) = 0`. The discriminant is `(1+β)² − 4β(1−ρ) = (1−β)² + 4βρ`, which matches. The smaller root is `gammaLoc`. The larger root is at least `(1+β)/(2β) ≥ 1` exactly when `β ≤ 1`, so `γ < 1` excludes it.

Degenerate cases:
- `β = 1`: the roots are `1 ∓ √ρ`.
- `β = 1, ρ = 0`: there is a double root at 1, excluded by `γ < 1`, so both sides are false.

**Unnecessary hypotheses.** `hρ` and `hρ1` are not needed:
- `ρ ≥ 1` gives a root `≤ 0` and a root `> 1`;
- `ρ < 0` with a negative discriminant gives no real root, and `Real.sqrt` then returns 0, so `gammaLoc = (1+β)/(2β) ≥ 1`.

In both cases the iff still holds. `hγ` is also not needed, since `gammaLoc > 0` exactly when `ρ < 1`. These hypotheses match the paper's range and do no harm. Lean allows `ρ = 0` where the paper requires `ρ > 0`, which is a mild generalization.

**Optional strengthening:** for `γ ∈ (0,1)`, `dL + ρ < 1 ↔ γ < gammaLoc ρ β`. This links the regimes `D < 1` and `D > 1` of Corollary 3(b) to the curve. The paper attributes that link to He et al. and does not claim it itself, so this is an addition, not a gap.

## Recommended actions, in priority order

1. **Add G2b** (finding 9), or record in the status table that G2 covers only "the joins are intrinsic". This is the change that makes the pilot match the plan and gives it non-shallow content.
2. **Reword the `Letters.lean` docstring** to say "isomorphic to", and note that the omitted constraints are needed for G3/G4 (finding 5).
3. **Restrict the classes before starting G3/G4:** factors are `K2` or words of length ≥ 2, at most one `K2` factor, and colors if automorphism counts are attempted.
4. **Optional:** C1b centering (finding 12); the C2c inequality version (finding 16).
