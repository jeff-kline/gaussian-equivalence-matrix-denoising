module

public import GaussEq.Basic

/-!
# Two-terminal graphs, series and parallel composition

Section 3.1 of the paper builds letters and words from single edges by parallel bundling and series
concatenation of two-terminal graphs. This file gives the two compositions on simple graphs.

* `series A B` identifies the terminal `t` of `A` with the terminal `s` of `B`; all other vertices stay
  separate. Its vertex type is `A.V ⊕ {v // v ≠ B.s}`.
* `parallel A B` identifies `A.s` with `B.s` and `A.t` with `B.t`; all other vertices stay separate.
  Its vertex type is `A.V ⊕ {v // v ≠ B.s ∧ v ≠ B.t}`.

The edges of a composite are the images of the edges of the parts (`imageGraph`), so two parallel
single edges give one edge, as in a simple graph.
-/

@[expose] public section

namespace GaussEq

/-- A two-terminal simple graph: a vertex type, a simple graph on it and two terminals. -/
structure TTG where
  V : Type
  G : SimpleGraph V
  s : V
  t : V

/-- The image of a simple graph under a vertex map (loops removed, edges symmetrized). -/
def imageGraph {V W : Type} (f : V → W) (G : SimpleGraph V) : SimpleGraph W :=
  SimpleGraph.fromRel fun x y => ∃ a b, G.Adj a b ∧ f a = x ∧ f b = y

/-- The single edge `K₂`, from `false` to `true`. -/
def K2 : TTG where
  V := Bool
  G := ⊤
  s := false
  t := true

open Classical in
/-- Vertex map of the second part of a series composition: `B.s ↦ A.t`. -/
noncomputable def seriesRight (A B : TTG) (v : B.V) : A.V ⊕ {w : B.V // w ≠ B.s} :=
  if h : v = B.s then Sum.inl A.t else Sum.inr ⟨v, h⟩

/-- Series composition: the terminal `t` of `A` is identified with the terminal `s` of `B`. -/
noncomputable def series (A B : TTG) : TTG where
  V := A.V ⊕ {w : B.V // w ≠ B.s}
  G := imageGraph Sum.inl A.G ⊔ imageGraph (seriesRight A B) B.G
  s := Sum.inl A.s
  t := seriesRight A B B.t

open Classical in
/-- Vertex map of the second part of a parallel composition: `B.s ↦ A.s`, `B.t ↦ A.t`. -/
noncomputable def parallelRight (A B : TTG) (v : B.V) :
    A.V ⊕ {w : B.V // w ≠ B.s ∧ w ≠ B.t} :=
  if h₁ : v = B.s then Sum.inl A.s
  else if h₂ : v = B.t then Sum.inl A.t
  else Sum.inr ⟨v, h₁, h₂⟩

/-- Parallel composition: the two pairs of terminals are identified. -/
noncomputable def parallel (A B : TTG) : TTG where
  V := A.V ⊕ {w : B.V // w ≠ B.s ∧ w ≠ B.t}
  G := imageGraph Sum.inl A.G ⊔ imageGraph (parallelRight A B) B.G
  s := Sum.inl A.s
  t := Sum.inl A.t

/-- Series concatenation of a nonempty list `L :: Ls`, associated to the right. -/
noncomputable def seriesList : TTG → List TTG → TTG
  | L, [] => L
  | L, M :: rest => series L (seriesList M rest)

/-- Parallel bundle of a nonempty list `F :: Fs`, associated to the right. -/
noncomputable def parallelList : TTG → List TTG → TTG
  | F, [] => F
  | F, G :: rest => parallel F (parallelList G rest)

/-- The joins of a series concatenation: the identified vertices between consecutive parts. -/
noncomputable def joins : (L : TTG) → (Ls : List TTG) → Set (seriesList L Ls).V
  | _, [] => ∅
  | L, M :: rest => insert (Sum.inl L.t) (seriesRight L (seriesList M rest) '' joins M rest)

end GaussEq

end
