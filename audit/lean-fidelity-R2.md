# Lean statement-fidelity audit R2: frozen pilot 662b398

**Auditor:** Claude Opus 5.5 (`claude-opus-5-5`), run as a subagent. The harness set reasoning effort to 15; it was not raised.

**Context seen:**
- the coordinator's task prompt, which states the questions and the intended readings;
- copies of the user's messages to the coordinator;
- the global CLAUDE.md and the memory index;
- `paper/main.tex` §3.1–3.4, through "Matrix product";
- the R1 report;
- these frozen files in full: `Restricted`, `Recovery`, `Overlap`, `PCAAlgebra`, `Letters`, `TwoTerminal`, `Basic` and the root file;
- `Compose.lean`: its signatures, its first 80 lines and lines 286–366. I did not open `Correction.lean`.

This is **not a blind review**.

**Method:** I checked by hand. No Lean toolchain is installed, so nothing was compiled. Every truth verdict below comes from a hand proof, which is sketched where it matters.

## Summary

- **All new statements are true as stated:** R1, R2, G2b, G3a, and C2c with its reduced hypotheses.
- **The restricted classes match the paper's §3.1 constraints.** Types are omitted, and this is harmless for the statements here.
- **Edge colorings are faithful.**
- **The overlap encoding is faithful** for G3a and G3b. It is a superset of the paper's patterns because types are omitted. It also always erases every eligible edge, and this loses nothing for these statements (finding 6).
- **G3a is exactly the paper's sentence.** Its proof is shallow, a five-line connectivity argument, as is the paper's.
- **G2b is one recursion step.** It gives "nearest join + first letter's edges". The iteration that recovers every letter is not stated (finding 4).
- **G3b is true in this encoding, even without types.** Stating it needs one change: P must be given in decomposed form, so that its first letter can be named (finding 9).

## Findings

### 1. `IsLetterR` / `IsFactorR` / `IsWordR`: FAITHFUL (types omitted)

**Length counts letters**, as in the paper. "Paths of odd length at least three in letters", where "a path in letters is a series concatenation". The example `A = gg*g` is a long factor with 3 letters. `IsWordR X n` sets `n = Ls.length + 1`, the number of letters, and factor words need `3 ≤ n` and `Odd n`. The paper's oddness is forced by types: every letter joins opposite types, and a factor runs row→column. With types omitted, `Odd n` keeps that parity.

**`n` is intrinsic.** It equals the number of joins plus 1 (G2), so a graph cannot carry two different lengths.

**The R1 non-uniqueness problems are gone:**
- **Nested one-letter bundles** cannot be factors, since `n ≥ 3`.
- **`K2` is a factor in only one way.** A word of `≥ 3` letters has `≥ 4` vertices, so it is never literally `K2`.
- **`K2 ∥ K2` is excluded** (finding 2).
- **No edges merge.** A factor word of length `≥ 3` has no `s–t` edge, so at most one `s–t` edge exists.

**Words are faithful.** The paper's "any nonempty path in letters" (P in the product) is `IsWordR P n` with `n ≥ 1`.

**What is omitted:** vertex types (the terminals' "opposite types", and type-respecting assignments) and the unordered parallel factors. Each paper letter is therefore isomorphic to an `IsLetterR`, not equal to one, which the `Letters.lean` docstring now states correctly.

### 2. "At most one K2" via `Pairwise`: FAITHFUL

`(F :: G :: Fs).Pairwise (fun X Y => X = K2 → Y ≠ K2)` says no two entries at positions `i < j` are both `K2`, which is "at most one".

Literal equality with `K2` is the right test. Every single-edge factor is literally `K2` (constructor `edge`), and every other factor has `≥ 4` vertices, so it is not `K2`.

### 3. `Coloring C X := Sym2 X.V → C`: FAITHFUL

The paper gives each edge its own color, evaluated on the cell irrespective of direction. `Sym2` encodes that.

Labels on non-edges and on the diagonal are never read. Since edges do not merge in the restricted classes (finding 1), every edge of a part keeps its own color. A coloring of the composite is therefore the same data as colorings of the parts.

### 4. G2b `first_letter_recovered`: true; FAITHFUL as one recursion step, WEAKER than the paper's full sentence

**Truth of (i).** By G2, every internal separator other than `j = inl A.t` lies in the `inr` part. In `series`, an edge between an `inl` vertex and an `inr` vertex must come from the edge `B.s ↦ inl A.t`. So every walk from `inl A.s` into the `inr` part passes through `j`.

`hB` is genuinely used. If B were disconnected, `Separates` would hold vacuously, and an interior vertex of A would count as a separator that a walk can reach without passing `j`.

**Truth of (ii), forward direction.** A simple path from `s` to `j` visits `j` only at its end. Before that it cannot enter the `inr` part, so all its edges lie between `inl` vertices. Such an edge cannot come from `imageGraph seriesRight B.G`, because that would make a loop at `j`.

**Truth of (ii), backward direction.** G1 puts every edge of A on a simple `A.s–A.t` path, and `inl` is an injective homomorphism.

**What it gives.** Combined with G2, (i) says `j` comes before every other join along every simple `s–t` path. Also, `j` is the unique internal separator with this property: the copy of an A-path reaches `j` while avoiding every `inr` vertex. That uniqueness is not stated, but it is immediate.

**Iteration, which is not stated.** To get the paper's "order is intrinsic" and "cutting there recovers the letters", G2b must be applied to B and transported along `seriesRight`. Two facts are needed:
- a simple path in `series A B` that starts at `j` and enters the `inr` part stays in the right part;
- that right part is a copy of B.

The existing `series_project` / `seriesRetract` API does most of this. Until a lemma does it, "every letter recovered, in order" is informal.

**B a single letter.** This case is covered: `hB : IsWord B` includes `Ls = []`. Then (i) is vacuous and (ii) still holds. The last letter is the complement of the first in the edge set, by the definition of the series graph. Nothing is missing in G2b itself.

**Invariance under isomorphism.** Both conditions are stated through walks and separation, so they are invariant under isomorphism, but no isomorphism statement is given. The paper's "automorphisms act letterwise" still needs that last step.

**Minimal fix:** add G2c, the list form: in `seriesList L Ls`, the edges of the k-th letter are exactly the edges on simple paths between the (k−1)-th and k-th cut points, where `s`, the joins in order, and `t` are the cut points. Alternatively, record in the status table: "G2b: first letter; iteration informal".

### 5. `Overlap`: FAITHFUL for "∀ overlap" statements; a superset of the paper's patterns (types omitted)

- **Partial injection.** `σ : B.V → Option P.V` with `inj` is exactly a partial bijection between vertex sets.
- **The join is shared.** `join : σ B.t = some P.s` is the paper's "the join u is shared".
- **`x` can coincide with `y`.** `σ B.s = some P.t` is allowed, and it is counted in `c = |dom σ|`.
- **`x ↦ u` and `u ↦ y` are excluded**, by injectivity and `B.s ≠ B.t`. This is correct: those indices must differ in their own injective sums.

**Types.** The paper's assignments respect types, so a vertex can coincide only with a vertex of the same type. Lean allows more patterns.
- **For G3a and G3b this does not matter.** They quantify over all overlaps, so the Lean statements are stronger, and they remain true: both proofs below never use types.
- **It does matter for any counting or existence statement.** Examples are "there are `a(B)` bijections" and sums over patterns. There, either a type function and `σ` preserving it must be added, or the count must be argued on the type-respecting subset.

### 6. `PairedB` / `PairedP`: FAITHFUL to the leading term; models only the maximal-erasure term

**What is faithful.** An edge `ab` of B and an edge `σa σb` of P are the same cell. Its constant term is `δ(c₁, c₂)`, which is nonzero exactly when the colors agree. That is what `cB s(a,b) = cP s(a',b')` checks.

**The gap.** The paper expands each shared edge into *both* the constant and the centered colors. A pattern with equal colors therefore also has terms in which an eligible edge is kept, as a centered color. Lean always erases.

**Why the gap is harmless here.**
- Keeping an edge can only stop vertices from being isolated. So "∃ survivor" under maximal erasure implies it for every term, and G3a is stronger as stated.
- A kept shared edge has two shared endpoints, both of which then survive. So a term with exactly one survivor must be the maximal-erasure term, and G3b loses nothing.

**Fix (docstring only):** say that only the term with every eligible constant taken is modeled, and that the other terms have at least as many survivors. A future statement of the counting bound would need an explicit "erased subset of eligible edges".

### 7. `Disappears` / `Survives`: FAITHFUL

**The outputs are kept fixed, and only those.** The outputs of `M_B M_P` are `x = B.s` and `y = P.t`. `Disappears v` requires `v ≠ B.s` and `σ v ≠ P.t`. The join `u` is internal (it is summed), and Lean lets it disappear. A vertex identified with `y` cannot disappear.

**Isolation is "all edges at `v` and at `σ v` paired".** Together these are the edges at the quotient vertex.

**Only shared vertices can disappear**, as the paper says. An unshared vertex keeps all its edges, and letters and words have no isolated vertices. This is why `Disappears` is defined only for shared `v`, and why `h = #Disappears`.

**`Survives v`** means `σ v` is defined and `v` does not disappear. So `h ≤ c − 1` exactly when some vertex survives.

### 8. G3a `exists_survivor`: true; FAITHFUL (exactly "At least one shared vertex does not disappear"); shallow

**Proof.** Suppose every shared vertex disappears. Then every B-neighbour of a shared vertex is shared, since `PairedB` forces `σ b` to be defined. B is connected (R1 and `Good.reach`), so `B.s` is shared. But `Disappears B.s` is false, a contradiction.

This is the paper's argument. It uses only the connectivity of B. `hP`, `n`, the colors and the restrictions are unused, and that does no harm.

Degenerate cases:
- **B = K2, `σ false = none`:** `u`'s only edge goes to an unshared vertex, so `u` survives.
- **B = K2, `σ false = some w`:** `x` survives.
- **`x` shared with `y`, or `x` shared at all:** `x` survives trivially.
- **Only the join shared:** `u` has a B-edge to an unshared vertex, so `u` survives.

### 9. G3b (proposed): true in this encoding; one encoding change needed

**Hand proof in Lean's encoding, without types or colors-as-types.** Assume exactly one survivor `w`.

**Case `w = u`.** The vertex `x` is unshared, since otherwise it would be a second survivor. Suppose some other vertex `v` is shared and disappears.
1. A walk from `v` to `x` must leave the shared set. It can only exit through a shared vertex that does not disappear, which is `u`.
2. But G1 puts `v` on a simple `x–u` path. That path's prefix from `x` to `v` avoids `u`. Contradiction.
3. So `dom σ = {u}`: this is concatenation.

**Case `w ≠ u`.** Then `u` disappears.
1. If `x` were unshared, every walk `u → x` would exit the disappeared set through `w`. Then `w` would be an internal separator of B, contradicting `IsLetter.not_separates`. So `w = x`.
2. Every vertex of B lies on a simple `x–u` path, and every vertex of such a path other than `x` disappears. So `σ` is total on B, and every B-edge is paired with its color.
3. Every P-edge at `σ(B ∖ x)` is paired. So `σ` is a colored isomorphism of B onto the induced subgraph `P[σB]`, attached to the rest of P only at `σx`.
4. If `σx = P.t`, every simple `P.s–P.t` path stays in `σB`, so `P = σB ≅ B*`.
5. Otherwise `σx` separates P (`P.t ∉ σB`, since disappearing vertices avoid `P.t`). So `σx` is a join `j_k`, and `σB` is letters 1..k.
6. If `k ≥ 2`, then `j₁` would pull back to an internal separator of B. So `k = 1`, and `σ : B ≅ L₁*` as colored graphs.

**What the proof needs.**
- G1 and G2.
- A lemma that every vertex of a letter or word has an edge. This is not yet stated, and the induction is easy.
- The unrestricted `IsLetter` / `IsWord` suffice, so the restricted hypotheses can be used through R1/R2.

**Encoding change needed first.** `hP : IsWordR P n` does not expose the first letter. So take `P := seriesList L Ls`, and add the first-letter vertex embedding:

```lean
noncomputable def firstEmb (L : TTG) : (Ls : List TTG) → L.V → (seriesList L Ls).V
  | [], v => v
  | _ :: _, v => Sum.inl v
```

The `[]` branch relies on `seriesList L [] ≡ L` being definitional. I expect it is, but did not check it in Lean. Note that `(seriesList L Ls).s = firstEmb L Ls L.s` in both branches.

**Proposed G3b:**

```lean
theorem Overlap.unique_survivor {C : Type} {B L : TTG} {Ls : List TTG}
    (hB : IsLetterR B) (hL : IsLetterR L) (hLs : ∀ X ∈ Ls, IsLetterR X)
    (O : Overlap B (seriesList L Ls)) (cB : Coloring C B) (cP : Coloring C (seriesList L Ls))
    (h1 : ∃! v, O.Survives cB cP v) :
    -- concatenation: only the join is shared
    (∀ v, (O.σ v).isSome → v = B.t) ∨
    -- cancellation: σ is a colored isomorphism of B onto the reversed first letter of P
    (∃ φ : B.G ≃g L.G, φ B.t = L.s ∧ φ B.s = L.t ∧
        (∀ a b, B.G.Adj a b → cB s(a, b) = cP s(firstEmb L Ls (φ a), firstEmb L Ls (φ b))) ∧
        ∀ v, O.σ v = some (firstEmb L Ls (φ v)))
```

In the second disjunct, `Ls = []` is the case `Q = ∅` (`x` coincides with `y`), and `Ls ≠ []` makes `x` internal in P.

**Recommended companion: G3b′, the converse.** Each disjunct gives exactly one survivor: `u` in the first, `x` in the second. Both are easy. The second uses the fact that a non-join vertex of `L₁` has only `L₁`-edges in P.

With the converse, the classification is an iff, which is what rule (ii) uses: the leading terms are exactly concatenation and, when `P = B*Q`, cancellation.

Optional upgrade: state both with `IsLetter` / `IsWord` (stronger, still true).

### 10. R1 / R2: true; FAITHFUL

Both follow by mutual induction, dropping the extra conjuncts.

**Optional fix:** add `IsFactorR.toIsFactor`. The mutual recursion will produce it anyway.

### 11. C2c `D_eq_one_iff` with `hρ1`, `hγ` dropped: true; FAITHFUL (a generalization of the paper's range)

The remaining hypotheses are `0 < β ≤ 1`, `0 ≤ ρ` and `γ < 1`.

1. `dL + ρ = 1` holds iff `(2βγ − (1+β))² = (1−β)² + 4βρ =: Δ`.
2. `Δ ≥ 0` because `ρ ≥ 0`.
3. Since `γ < 1` and `β ≤ 1`, `2βγ < 2β ≤ 1 + β`, so the base of the square is negative and equals `−√Δ`. This is exactly `γ = gammaLoc`.

I traced the supplied proof (it has no `sorry`) step by step, including both `linear_combination` coefficients, and it matches this argument. Not compiled.

`hρ` is also unnecessary for truth, as R1 noted, but the proof uses it for `hdisc`. Harmless.

### 12. `Letters.lean` docstring: R1 finding 5 resolved

It now says "isomorphic … and the theorems, which are invariant under such isomorphisms". It also points to the restricted classes.

## Recommended actions

1. **Before G3b:**
   - add `firstEmb`, or take P as `seriesList L Ls`;
   - add the lemma that every vertex of a letter or word has an edge, or lies on a simple terminal path.
2. **State G3b as above, together with its converse G3b′.** This is the non-shallow rung. Its proof uses G1, G2 and the separator argument twice.
3. **Status table:** G2b is "first letter recovered; iteration informal" unless G2c is added. G3a is "faithful; shallow".
4. **`Overlap.lean` docstring:** say that only the maximal-erasure term is modeled, and that types are omitted. Both are harmless for ∀-statements, and both must be revisited before any pattern count, such as the `a(B)` bijections.
