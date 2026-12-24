module

public import GaussEq.Restricted
public import GaussEq.Decomposition

/-!
# Entrywise product: creation and removal (paper, Section 3.4, "Entrywise product", rule (i))

At a cell, a scalar graph `Q` (a parallel collection of factors) is multiplied by a long scalar factor
`A` (a word of length at least three). Both terminals are shared; an overlap specifies which internal
vertices of `A` coincide with vertices of `Q`. The paper: "equality requires every internal
identification to disappear. ... Connectedness after deleting the terminals forces the whole factor to
pair, and the same reasoning on the opposite internal component shows the pairing covers one whole copy
there. Otherwise no internal vertex is shared. This gives exactly creation and removal."

G4 states this classification; G4' that the removal pattern indeed has every shared internal vertex
disappearing (for creation this is vacuous). Vertex types are omitted, and every eligible shared edge is
paired, as in `GaussEq.Overlap`. The empty scalar graph (no factors) is not covered; there only the
terminals can be shared.
-/

@[expose] public section

namespace GaussEq

/-- `e` embeds `X` as one of the factors of the parallel collection `parallelList F Fs`. -/
inductive FactorEmb (X : TTG) : (F : TTG) → (Fs : List TTG) → (X.V → (parallelList F Fs).V) → Prop
  | headNil : FactorEmb X X [] (fun v => v)
  | headCons (G : TTG) (Gs : List TTG) : FactorEmb X X (G :: Gs) (fun v => Sum.inl v)
  | tail (F G : TTG) (Gs : List TTG) (e : X.V → (parallelList G Gs).V) :
      FactorEmb X G Gs e → FactorEmb X F (G :: Gs) (fun v => parallelRight F (parallelList G Gs) (e v))

/-- An overlap in the entrywise product of `A` and `Q`: a partial injection sharing both terminals. -/
structure OverlapE (A Q : TTG) where
  σ : A.V → Option Q.V
  inj : ∀ a b w, σ a = some w → σ b = some w → a = b
  map_s : σ A.s = some Q.s
  map_t : σ A.t = some Q.t

namespace OverlapE

variable {C : Type} {A Q : TTG} (O : OverlapE A Q) (cA : Coloring C A) (cQ : Coloring C Q)

/-- The edge `ab` of `A` pairs with an edge of `Q` of the same color. -/
def PairedA (a b : A.V) : Prop :=
  A.G.Adj a b ∧ ∃ a' b', O.σ a = some a' ∧ O.σ b = some b' ∧ Q.G.Adj a' b' ∧ cA s(a, b) = cQ s(a', b')

/-- The edge `a'b'` of `Q` pairs with an edge of `A` of the same color. -/
def PairedQ (a' b' : Q.V) : Prop :=
  Q.G.Adj a' b' ∧ ∃ a b, O.σ a = some a' ∧ O.σ b = some b' ∧ A.G.Adj a b ∧ cA s(a, b) = cQ s(a', b')

/-- An internal vertex `v` of `A` disappears: it is shared and every edge at `v` in `A` and at its image
in `Q` has paired. -/
def Disappears (v : A.V) : Prop :=
  IsInternal A v ∧ ∃ w, O.σ v = some w ∧
    (∀ b, A.G.Adj v b → O.PairedA cA cQ v b) ∧ (∀ w', Q.G.Adj w w' → O.PairedQ cA cQ w w')

/-- The removal pattern: `σ` maps `A` by a terminal-preserving, color-preserving isomorphism onto one
factor `X` of `Q`. -/
def IsRemoval {F : TTG} {Fs : List TTG} (O : OverlapE A (parallelList F Fs))
    (cA : Coloring C A) (cQ : Coloring C (parallelList F Fs)) : Prop :=
  ∃ (X : TTG) (e : X.V → (parallelList F Fs).V), FactorEmb X F Fs e ∧
    ∃ φ : TTG.Iso A X, (∀ a b, A.G.Adj a b → cA s(a, b) = cQ s(e (φ.φ a), e (φ.φ b))) ∧
      ∀ v, O.σ v = some (e (φ.φ v))

end OverlapE

/-- **G4.** If every shared internal vertex of the long factor `A` disappears, then either no internal
vertex of `A` is shared (creation) or the overlap is a removal of one whole factor isomorphic to `A`. -/
theorem OverlapE.creation_or_removal {C : Type} {A F : TTG} {Fs : List TTG} {n : ℕ}
    (hA : IsWordR A n) (hn : 3 ≤ n) (hF : IsFactorR F) (hFs : ∀ X ∈ Fs, IsFactorR X)
    (hK2 : (F :: Fs).Pairwise (fun X Y => X = K2 → Y ≠ K2))
    (O : OverlapE A (parallelList F Fs)) (cA : Coloring C A) (cQ : Coloring C (parallelList F Fs))
    (h : ∀ v, IsInternal A v → (O.σ v).isSome → O.Disappears cA cQ v) :
    (∀ v, IsInternal A v → O.σ v = none) ∨ O.IsRemoval cA cQ := by
  sorry

/-- **G4'.** In a removal every internal vertex of `A` is shared and disappears. -/
theorem OverlapE.removal_disappears {C : Type} {A F : TTG} {Fs : List TTG} {n : ℕ}
    (hA : IsWordR A n) (hn : 3 ≤ n) (hF : IsFactorR F) (hFs : ∀ X ∈ Fs, IsFactorR X)
    (O : OverlapE A (parallelList F Fs)) (cA : Coloring C A) (cQ : Coloring C (parallelList F Fs))
    (h : O.IsRemoval cA cQ) :
    ∀ v, IsInternal A v → O.Disappears cA cQ v := by
  sorry

end GaussEq

end
