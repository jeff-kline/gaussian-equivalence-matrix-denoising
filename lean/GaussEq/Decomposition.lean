module

public import GaussEq.Recovery

/-!
# The letter decomposition of a word is intrinsic (paper, Section 3.4, "Graph structure")

"Their order is intrinsic, as seen along any simple terminal-to-terminal path. Cutting there recovers
the letters." `GaussEq.Recovery` proves one step of this (the first letter). The list form below says
that a word determines its letters: two letter decompositions of terminal-isomorphic words have the
same length and terminal-isomorphic letters in the same order.
-/

@[expose] public section

namespace GaussEq

/-- A graph isomorphism preserving both terminals. -/
structure TTG.Iso (A B : TTG) where
  φ : A.G ≃g B.G
  map_s : φ A.s = B.s
  map_t : φ A.t = B.t

/-- **G2c.** The letters of a word, in order, are determined up to terminal-preserving isomorphism. -/
theorem decomposition_unique {L L' : TTG} {Ls Ls' : List TTG}
    (hL : IsLetter L) (hLs : ∀ X ∈ Ls, IsLetter X) (hL' : IsLetter L') (hLs' : ∀ X ∈ Ls', IsLetter X)
    (e : TTG.Iso (seriesList L Ls) (seriesList L' Ls')) :
    Nonempty (TTG.Iso L L') ∧ List.Forall₂ (fun X Y => Nonempty (TTG.Iso X Y)) Ls Ls' := by
  sorry

end GaussEq

end
