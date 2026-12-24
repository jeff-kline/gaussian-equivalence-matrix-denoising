module

public import GaussEq.Letters

/-!
# Restricted letters and words (paper, Section 3.1)

The paper's factors of a bundle are at most one single edge and words of odd length at least three
(length counted in letters). These classes add those constraints to `IsLetter`, `IsFactor`, `IsWord`;
they are what the overlap classification of `GaussEq.Overlap` needs. Edge colors are arbitrary labels
on the edges of the underlying graph (`Coloring`), so no separate colored composition is needed.
Vertex types (row/column) are still omitted.
-/

@[expose] public section

namespace GaussEq

/-- An edge coloring: an arbitrary label on each unordered pair (only edges matter). -/
abbrev Coloring (C : Type) (X : TTG) : Type := Sym2 X.V → C

mutual
/-- Restricted letters: a single edge, or a bundle of at least two restricted factors of which at most
one is the single edge. -/
inductive IsLetterR : TTG → Prop
  | edge : IsLetterR K2
  | bundle (F G : TTG) (Fs : List TTG) :
      IsFactorR F → IsFactorR G → (∀ X ∈ Fs, IsFactorR X) →
      (F :: G :: Fs).Pairwise (fun X Y => X = K2 → Y ≠ K2) →
      IsLetterR (parallelList F (G :: Fs))

/-- Restricted factors: the single edge, or a restricted word of odd length at least three. -/
inductive IsFactorR : TTG → Prop
  | edge : IsFactorR K2
  | word (X : TTG) (n : ℕ) : IsWordR X n → 3 ≤ n → Odd n → IsFactorR X

/-- Restricted words of length `n` (in letters). -/
inductive IsWordR : TTG → ℕ → Prop
  | mk (L : TTG) (Ls : List TTG) :
      IsLetterR L → (∀ X ∈ Ls, IsLetterR X) → IsWordR (seriesList L Ls) (Ls.length + 1)
end

/-- **R1.** Restricted letters are letters. -/
theorem IsLetterR.toIsLetter {X : TTG} (h : IsLetterR X) : IsLetter X := by
  refine IsLetterR.rec (motive_1 := fun X _ => IsLetter X) (motive_2 := fun X _ => IsFactor X)
    (motive_3 := fun X _ _ => IsWord X) ?_ ?_ ?_ ?_ ?_ h
  · exact IsLetter.edge
  · intro F G Fs _ _ _ _ ihF ihG ihFs
    exact IsLetter.bundle F G Fs ihF ihG ihFs
  · exact IsFactor.edge
  · intro X _ _ _ _ ih
    exact IsFactor.word X ih
  · intro L Ls _ _ ihL ihLs
    exact IsWord.mk L Ls ihL ihLs

/-- **R2.** Restricted words are words. -/
theorem IsWordR.toIsWord {X : TTG} {n : ℕ} (h : IsWordR X n) : IsWord X := by
  cases h with
  | mk L Ls hL hLs => exact IsWord.mk L Ls hL.toIsLetter fun Y hY => (hLs Y hY).toIsLetter

end GaussEq

end
