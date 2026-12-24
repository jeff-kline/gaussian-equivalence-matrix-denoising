module

public import GaussEq.TwoTerminal

/-!
# Letters and words (paper, Section 3.1) and their structure (Section 3.4, "Graph structure")

A letter is a single edge, or a parallel bundle of at least two factors sharing exactly their
terminals. A factor is a single edge or a word. A word is a nonempty series concatenation of letters.

The paper further requires vertex types (row/column), odd factor lengths at least three, at most one
single-edge factor, and colors. None of these is used by the structural facts below, so the
definitions here omit them: every letter or word of the paper is an `IsLetter` or `IsWord` here, and the
theorems apply to it.
-/

@[expose] public section

namespace GaussEq

mutual
/-- Letters: a single edge, or a parallel bundle of at least two factors. -/
inductive IsLetter : TTG → Prop
  | edge : IsLetter K2
  | bundle (F G : TTG) (Fs : List TTG) :
      IsFactor F → IsFactor G → (∀ X ∈ Fs, IsFactor X) → IsLetter (parallelList F (G :: Fs))

/-- Factors of a bundle: a single edge or a word. -/
inductive IsFactor : TTG → Prop
  | edge : IsFactor K2
  | word (X : TTG) : IsWord X → IsFactor X

/-- Words: nonempty series concatenations of letters. -/
inductive IsWord : TTG → Prop
  | mk (L : TTG) (Ls : List TTG) : IsLetter L → (∀ X ∈ Ls, IsLetter X) → IsWord (seriesList L Ls)
end

/-- `v` is an internal vertex: neither terminal. -/
def IsInternal (X : TTG) (v : X.V) : Prop := v ≠ X.s ∧ v ≠ X.t

/-- `v` separates the terminals: every walk from `s` to `t` visits `v`. -/
def Separates (X : TTG) (v : X.V) : Prop := ∀ p : X.G.Walk X.s X.t, v ∈ p.support

/-- Every edge lies on a simple path (a `Walk.IsPath`) from `s` to `t`. -/
def EdgesOnPaths (X : TTG) : Prop :=
  ∀ e ∈ X.G.edgeSet, ∃ p : X.G.Walk X.s X.t, p.IsPath ∧ e ∈ p.edges

/-- **G1 (letters).** A letter has distinct terminals, every edge lies on a simple terminal-to-terminal
path, and no internal vertex separates its terminals (paper, Section 3.4: "Every edge of a letter or word
lies on some simple terminal-to-terminal path. A letter has no internal vertex separating its
terminals."). -/
theorem IsLetter.structure {X : TTG} (h : IsLetter X) :
    X.s ≠ X.t ∧ EdgesOnPaths X ∧ ∀ v, IsInternal X v → ¬ Separates X v := by
  sorry

/-- **G1 (words).** A word has distinct terminals, its terminals are joined by a walk, and every edge
lies on a simple terminal-to-terminal path. -/
theorem IsWord.structure {X : TTG} (h : IsWord X) :
    X.s ≠ X.t ∧ X.G.Reachable X.s X.t ∧ EdgesOnPaths X := by
  sorry

/-- **G2 (joins).** In a word `L :: Ls`, the internal vertices that separate the terminals are exactly
the joins between consecutive letters (paper, Section 3.4: "In a word the internal separating vertices
are exactly the joins between letters."). -/
theorem separating_iff_join (L : TTG) (Ls : List TTG) (hL : IsLetter L)
    (hLs : ∀ X ∈ Ls, IsLetter X) (v : (seriesList L Ls).V) :
    (IsInternal (seriesList L Ls) v ∧ Separates (seriesList L Ls) v) ↔ v ∈ joins L Ls := by
  sorry

end GaussEq

end
