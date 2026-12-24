module

public import GaussEq.Letters

/-!
# Cutting a word at its first join recovers its first letter (paper, Section 3.4)

"Their order is intrinsic, as seen along any simple terminal-to-terminal path. Cutting there recovers the
letters, since the part between successive cuts consists of all edges on those segments."

For a word `series A B` (first letter `A`, rest `B`) with first join `j = inl A.t`:
(i) every walk from `s` to another internal separating vertex passes through `j`, so `j` is the
separating vertex nearest to `s`; and (ii) the edges on simple paths from `s` to `j` are exactly the
edges of the first letter. Applied repeatedly to the rest of the word, this recovers every letter in order
from the graph alone.
-/

@[expose] public section

namespace GaussEq

/-- **G2b.** The first join is the internal separator nearest to `s`, and the edges on simple paths from
`s` to it are exactly the edges of the first letter. -/
theorem first_letter_recovered (A B : TTG) (hA : IsLetter A) (hB : IsWord B) :
    (∀ v : (series A B).V, IsInternal (series A B) v → Separates (series A B) v →
        v ≠ Sum.inl A.t → ∀ p : (series A B).G.Walk (series A B).s v, Sum.inl A.t ∈ p.support) ∧
    (∀ e : Sym2 (series A B).V,
        (∃ p : (series A B).G.Walk (series A B).s (Sum.inl A.t), p.IsPath ∧ e ∈ p.edges) ↔
        e ∈ Sym2.map Sum.inl '' A.G.edgeSet) := by
  sorry

end GaussEq

end
