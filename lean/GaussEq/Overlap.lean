module

public import GaussEq.Restricted

/-!
# Overlaps in a matrix product (paper, Section 3.4, "A counting bound" and "Matrix product")

In the product `M_B M_P` of a letter `B : x → u` and a word `P : u → y`, the proof multiplies two
injective sums and specifies which vertices of `B` coincide with vertices of `P`: a partial injection
`σ` from `B`'s vertices to `P`'s, with the join shared (`σ B.t = P.s`). An edge of `B` and an edge of
`P` whose endpoints correspond pair off (become a constant) when their colors agree. A shared vertex
disappears when every edge at it, on both sides, has paired, unless it is an output vertex (`x = B.s`,
or a vertex identified with `y = P.t`), which is kept fixed.

The counting bound gives each overlap pattern the order `n^{1+h-c}`, with `c` shared and `h`
disappearing vertices. The paper's first step is that at least one shared vertex survives, so
`h ≤ c - 1`; this file states that step (G3a). `GaussEq.Classify` classifies the patterns with exactly
one survivor (G3b).

Two simplifications, neither of which affects statements about all overlaps: vertex types are omitted,
so more patterns are allowed than in the paper; and every eligible shared edge is paired, which is the
term of the expansion relevant to survivors (a kept shared edge makes both its endpoints survive).
They would matter for counting patterns, which is not formalized.
-/

@[expose] public section

namespace GaussEq

/-- An overlap of a letter `B` with a word `P` in the product `B P`: a partial injection of vertices
sharing the join. -/
structure Overlap (B P : TTG) where
  σ : B.V → Option P.V
  inj : ∀ a b w, σ a = some w → σ b = some w → a = b
  join : σ B.t = some P.s

namespace Overlap

variable {C : Type} {B P : TTG} (O : Overlap B P) (cB : Coloring C B) (cP : Coloring C P)

/-- The edge `ab` of `B` pairs with an edge of `P` of the same color. -/
def PairedB (a b : B.V) : Prop :=
  B.G.Adj a b ∧ ∃ a' b', O.σ a = some a' ∧ O.σ b = some b' ∧ P.G.Adj a' b' ∧ cB s(a, b) = cP s(a', b')

/-- The edge `a'b'` of `P` pairs with an edge of `B` of the same color. -/
def PairedP (a' b' : P.V) : Prop :=
  P.G.Adj a' b' ∧ ∃ a b, O.σ a = some a' ∧ O.σ b = some b' ∧ B.G.Adj a b ∧ cB s(a, b) = cP s(a', b')

/-- A shared vertex `v` of `B` disappears: it is not an output vertex, and every edge at `v` in `B` and
every edge at its image in `P` has paired. -/
def Disappears (v : B.V) : Prop :=
  v ≠ B.s ∧ ∃ w, O.σ v = some w ∧ w ≠ P.t ∧
    (∀ b, B.G.Adj v b → O.PairedB cB cP v b) ∧ (∀ w', P.G.Adj w w' → O.PairedP cB cP w w')

/-- A shared vertex that does not disappear. -/
def Survives (v : B.V) : Prop := (O.σ v).isSome ∧ ¬ O.Disappears cB cP v

end Overlap

/-- **G3a.** In every overlap of a restricted letter with a word, some shared vertex survives (paper: "At
least one shared vertex does not disappear."). Only the connectivity of the letter is used, so `P` may be
any two-terminal graph. -/
theorem Overlap.exists_survivor {C : Type} {B P : TTG} (hB : IsLetterR B)
    (O : Overlap B P) (cB : Coloring C B) (cP : Coloring C P) :
    ∃ v, O.Survives cB cP v := by
  by_contra h
  have hdis : ∀ v, (O.σ v).isSome → O.Disappears cB cP v := fun v hv =>
    by_contra fun hn => h ⟨v, hv, hn⟩
  -- Sharedness propagates along walks of `B`, since every edge at a disappearing vertex pairs.
  have key : ∀ {x y : B.V}, B.G.Walk x y → (O.σ x).isSome → (O.σ y).isSome := by
    intro x y p
    induction p with
    | nil => exact id
    | cons hadj _ ih =>
      intro hx
      apply ih
      obtain ⟨_, _, _, _, hb, _⟩ := hdis _ hx
      obtain ⟨_, _, _, _, hb', _⟩ := hb _ hadj
      rw [hb']
      rfl
  obtain ⟨p⟩ := hB.toIsLetter.good.reach.symm
  have ht : (O.σ B.t).isSome := by
    rw [O.join]
    rfl
  exact (hdis _ (key p ht)).1 rfl

end GaussEq

end
