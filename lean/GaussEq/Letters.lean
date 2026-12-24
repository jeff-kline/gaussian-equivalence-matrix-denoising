module

public import GaussEq.TwoTerminal
public import GaussEq.Compose

/-!
# Letters and words (paper, Section 3.1) and their structure (Section 3.4, "Graph structure")

A letter is a single edge, or a parallel bundle of at least two factors sharing exactly their
terminals. A factor is a single edge or a word. A word is a nonempty series concatenation of letters.

The paper further requires vertex types (row/column), odd factor lengths at least three, at most one
single-edge factor, and colors. None of these is used by the structural facts below, so the
definitions here omit them: every letter or word of the paper is isomorphic (by a terminal-preserving
graph isomorphism) to an `IsLetter` or `IsWord` here, and the theorems, which are invariant under such
isomorphisms, apply to it. The restricted classes of `GaussEq.Restricted` add back the length and
single-edge constraints.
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

/-- A factor, letter or word built from good parts is good: the simultaneous induction. -/
theorem IsLetter.good {X : TTG} (h : IsLetter X) : Good X := by
  refine IsLetter.rec (motive_1 := fun X _ => Good X) (motive_2 := fun X _ => Good X)
    (motive_3 := fun X _ => Good X) ?_ ?_ ?_ ?_ ?_ h
  · exact good_K2
  · intro F G Fs _ _ _ ihF ihG ihFs
    exact good_parallel ihF (good_parallelList Fs G ihG ihFs)
  · exact good_K2
  · intro X _ ih
    exact ih
  · intro L Ls _ _ ihL ihLs
    exact good_seriesList Ls L ihL ihLs

theorem IsWord.good {X : TTG} (h : IsWord X) : Good X := by
  cases h with
  | mk L Ls hL hLs => exact good_seriesList Ls L hL.good fun Y hY => (hLs Y hY).good

theorem IsFactor.good {X : TTG} (h : IsFactor X) : Good X := by
  cases h with
  | edge => exact good_K2
  | word _ hX => exact hX.good

theorem IsLetter.not_separates {X : TTG} (h : IsLetter X) (v : X.V) (hv : IsInternal X v) :
    ¬ Separates X v := by
  intro hsep
  cases h with
  | edge =>
    obtain ⟨h1, h2⟩ := hv
    change Bool at v
    change v ≠ false at h1
    change v ≠ true at h2
    cases v
    · exact h1 rfl
    · exact h2 rfl
  | bundle F G Fs hF hG hFs =>
    obtain ⟨p, hp⟩ := parallel_avoid hF.good
      (good_parallelList Fs G hG.good fun Y hY => (hFs Y hY).good) v hv.1 hv.2
    exact hp (hsep p)

/-- Separating internal vertices of a series composition whose first part has none. -/
theorem series_separating_iff {A B : TTG} (hA : Good A) (hB : Good B)
    (hAsep : ∀ a, IsInternal A a → ¬ Separates A a) (v : (series A B).V) :
    (IsInternal (series A B) v ∧ Separates (series A B) v) ↔
      v = Sum.inl A.t ∨ ∃ w, (IsInternal B w ∧ Separates B w) ∧ seriesRight A B w = v := by
  have ht : (series A B).t = Sum.inr ⟨B.t, hB.ne.symm⟩ := seriesRight_of_ne A B hB.ne.symm
  constructor
  · rintro ⟨⟨h1, h2⟩, hsep⟩
    rcases v with a | ⟨w, hw⟩
    · by_cases hat : a = A.t
      · exact Or.inl (by rw [hat])
      · exfalso
        have has : a ≠ A.s := fun e => h1 (by rw [e]; rfl)
        have hex : ∃ p : A.G.Walk A.s A.t, a ∉ p.support := by
          by_contra hc
          exact hAsep a ⟨has, hat⟩ fun p => by_contra fun hp => hc ⟨p, hp⟩
        obtain ⟨p, hp⟩ := hex
        obtain ⟨q⟩ := hB.reach
        exact series_avoid_left p q hp hat (hsep _)
    · have e : seriesRight A B w = Sum.inr ⟨w, hw⟩ := seriesRight_of_ne A B hw
      refine Or.inr ⟨w, ⟨⟨hw, fun hwt => h2 ?_⟩, ?_⟩, e⟩
      · subst hwt
        exact ht.symm
      · refine (series_sep_right_iff hA hw).mp ?_
        rw [e]
        exact hsep
  · rintro (rfl | ⟨w, ⟨⟨hws, hwt⟩, hsep⟩, rfl⟩)
    · refine ⟨⟨fun e => hA.ne (Sum.inl.inj e).symm, fun e => ?_⟩, fun p => ?_⟩
      · rw [ht] at e
        cases e
      · refine series_through p ⟨A.s, rfl⟩ fun a e => ?_
        rw [ht] at e
        cases e
    · refine ⟨⟨fun e => ?_, fun e => hwt (seriesRight_injective A B e)⟩,
        (series_sep_right_iff hA hws).mpr hsep⟩
      exact hws (seriesRight_eq_inl e).1

/-- **G1 (letters).** A letter has distinct terminals, every edge lies on a simple terminal-to-terminal
path, and no internal vertex separates its terminals (paper, Section 3.4: "Every edge of a letter or word
lies on some simple terminal-to-terminal path. A letter has no internal vertex separating its
terminals."). -/
theorem IsLetter.structure {X : TTG} (h : IsLetter X) :
    X.s ≠ X.t ∧ EdgesOnPaths X ∧ ∀ v, IsInternal X v → ¬ Separates X v := by
  exact ⟨h.good.ne, h.good.edges, h.not_separates⟩

/-- **G1 (words).** A word has distinct terminals, its terminals are joined by a walk, and every edge
lies on a simple terminal-to-terminal path. -/
theorem IsWord.structure {X : TTG} (h : IsWord X) :
    X.s ≠ X.t ∧ X.G.Reachable X.s X.t ∧ EdgesOnPaths X := by
  exact ⟨h.good.ne, h.good.reach, h.good.edges⟩

/-- **G2 (joins).** In a word `L :: Ls`, the internal vertices that separate the terminals are exactly
the joins between consecutive letters (paper, Section 3.4: "In a word the internal separating vertices
are exactly the joins between letters."). -/
theorem separating_iff_join (L : TTG) (Ls : List TTG) (hL : IsLetter L)
    (hLs : ∀ X ∈ Ls, IsLetter X) (v : (seriesList L Ls).V) :
    (IsInternal (seriesList L Ls) v ∧ Separates (seriesList L Ls) v) ↔ v ∈ joins L Ls := by
  induction Ls generalizing L with
  | nil =>
    exact ⟨fun h => (hL.not_separates v h.1 h.2).elim, fun h => h.elim⟩
  | cons M rest ih =>
    have hM : IsLetter M := hLs M List.mem_cons_self
    have hrest : ∀ X ∈ rest, IsLetter X := fun X hX => hLs X (List.mem_cons_of_mem _ hX)
    refine (series_separating_iff hL.good
      (good_seriesList rest M hM.good fun X hX => (hrest X hX).good) hL.not_separates v).trans ?_
    simp only [joins]
    exact or_congr Iff.rfl (exists_congr fun w => and_congr (ih M hM hrest w) Iff.rfl)

end GaussEq

end
