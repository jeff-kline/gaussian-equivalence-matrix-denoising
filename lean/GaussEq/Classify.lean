module

public import GaussEq.Overlap

/-!
# Overlaps with exactly one survivor (paper, Section 3.4, "Matrix product", rule (ii))

The paper: "Equality requires the letter to be shared either at the join alone, which is the
concatenation, or whole and paired onto `P`'s first letter, reversed: by Lemma 1 the shared part is then
all of `B`. This happens exactly when `P = B* Q`."

For a letter `B` and a word `P = seriesList L Ls` with first letter `L`, G3b says that an overlap with
exactly one surviving shared vertex is either the concatenation (only the join shared) or the
cancellation (all of `B` shared, mapped by a graph isomorphism onto `L` with terminals exchanged and
colors preserved). G3b' is the converse: both patterns have exactly one survivor.
-/

@[expose] public section

namespace GaussEq

/-- The embedding of the first letter `L` into the word `seriesList L Ls`. -/
noncomputable def firstEmb (L : TTG) : (Ls : List TTG) → L.V → (seriesList L Ls).V
  | [], v => v
  | _ :: _, v => Sum.inl v

/-- The cancellation pattern: `σ` maps `B` onto the first letter `L` of `P` by a graph isomorphism `φ`
that exchanges the terminals (`B*` = `L`) and preserves colors. -/
def IsCancellation {C : Type} {B L : TTG} {Ls : List TTG} (O : Overlap B (seriesList L Ls))
    (cB : Coloring C B) (cP : Coloring C (seriesList L Ls)) : Prop :=
  ∃ φ : B.G ≃g L.G, φ B.t = L.s ∧ φ B.s = L.t ∧
    (∀ a b, B.G.Adj a b → cB s(a, b) = cP s(firstEmb L Ls (φ a), firstEmb L Ls (φ b))) ∧
    ∀ v, O.σ v = some (firstEmb L Ls (φ v))

/-- The concatenation pattern: only the join is shared. -/
def IsConcatenation {B P : TTG} (O : Overlap B P) : Prop :=
  ∀ v, (O.σ v).isSome → v = B.t

/-- **G3b.** An overlap of a restricted letter with a restricted word that has exactly one surviving
shared vertex is a concatenation or a cancellation. -/
theorem Overlap.unique_survivor {C : Type} {B L : TTG} {Ls : List TTG}
    (hB : IsLetterR B) (hL : IsLetterR L) (hLs : ∀ X ∈ Ls, IsLetterR X)
    (O : Overlap B (seriesList L Ls)) (cB : Coloring C B) (cP : Coloring C (seriesList L Ls))
    (h1 : ∃! v, O.Survives cB cP v) :
    IsConcatenation O ∨ IsCancellation O cB cP := by
  sorry

/-- **G3b' (concatenation).** In a concatenation exactly one shared vertex (the join) survives. -/
theorem Overlap.concatenation_unique_survivor {C : Type} {B P : TTG} (hB : IsLetterR B)
    (O : Overlap B P) (cB : Coloring C B) (cP : Coloring C P) (h : IsConcatenation O) :
    ∃! v, O.Survives cB cP v := by
  sorry

/-- **G3b' (cancellation).** In a cancellation exactly one shared vertex (the one mapped to the end of
the first letter of `P`) survives. -/
theorem Overlap.cancellation_unique_survivor {C : Type} {B L : TTG} {Ls : List TTG}
    (hB : IsLetterR B) (hL : IsLetterR L) (hLs : ∀ X ∈ Ls, IsLetterR X)
    (O : Overlap B (seriesList L Ls)) (cB : Coloring C B) (cP : Coloring C (seriesList L Ls))
    (h : IsCancellation O cB cP) :
    ∃! v, O.Survives cB cP v := by
  sorry

end GaussEq

end
