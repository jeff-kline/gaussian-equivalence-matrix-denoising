module

public import GaussEq.Restricted

/-!
# Connectivity of long words after deleting a terminal

Helpers for `GaussEq.Entrywise`: in a word of at least two letters there is no edge between the two
terminals, and the internal vertices are connected through internal vertices.
-/

@[expose] public section

namespace GaussEq

open SimpleGraph

/-- Every vertex is connected to the first terminal. -/
def EConn (X : TTG) : Prop := ∀ v, X.G.Reachable X.s v

/-- The interior is connected: a property invariant along edges between internal vertices is shared by
all internal vertices. -/
def IntConn (X : TTG) : Prop :=
  ∀ P : X.V → Prop, (∀ a b, X.G.Adj a b → IsInternal X a → IsInternal X b → (P a ↔ P b)) →
    ∀ a b, IsInternal X a → IsInternal X b → P a → P b

theorem econn_K2 : EConn K2 := by
  intro v
  have hadj : K2.G.Adj false true := by
    change (⊤ : SimpleGraph Bool).Adj false true
    simp
  change Bool at v
  cases v
  · exact Reachable.refl _
  · exact hadj.reachable

theorem econn_series {A B : TTG} (hA : EConn A) (hB : EConn B) : EConn (series A B) := by
  intro v
  rcases v with a | w
  · exact (hA a).map (seriesLeftHom A B)
  · have h1 : (series A B).G.Reachable (series A B).s (seriesLeftHom A B A.t) :=
      (hA A.t).map (seriesLeftHom A B)
    have h2 : (series A B).G.Reachable (seriesRight A B B.s) (seriesRight A B w.1) :=
      (hB w.1).map (seriesRightHom A B)
    rw [seriesRight_s, seriesRight_of_ne A B w.2] at h2
    exact h1.trans h2

theorem econn_parallel {A B : TTG} (hA : EConn A) (hB : EConn B) (hne : A.s ≠ A.t) :
    EConn (parallel A B) := by
  intro v
  rcases v with a | w
  · exact (hA a).map (parallelLeftHom A B)
  · have h2 : (parallel A B).G.Reachable (parallelRight A B B.s) (parallelRight A B w.1) :=
      (hB w.1).map (parallelRightHom A B hne)
    have e : parallelRight A B w.1 = Sum.inr w :=
      (dite_eq_right w.2.1).trans (dite_eq_right w.2.2)
    rw [parallelRight_s, e] at h2
    exact h2

theorem econn_parallelList :
    ∀ (Fs : List TTG) (F : TTG), Good F → EConn F → (∀ X ∈ Fs, Good X) → (∀ X ∈ Fs, EConn X) →
      EConn (parallelList F Fs)
  | [], _, _, hF, _, _ => hF
  | G :: rest, _, hg, hF, hgs, hFs =>
    econn_parallel hF (econn_parallelList rest G (hgs G List.mem_cons_self) (hFs G List.mem_cons_self)
      (fun X hX => hgs X (List.mem_cons_of_mem _ hX))
      (fun X hX => hFs X (List.mem_cons_of_mem _ hX))) hg.ne

theorem econn_seriesList :
    ∀ (Ls : List TTG) (L : TTG), EConn L → (∀ X ∈ Ls, EConn X) → EConn (seriesList L Ls)
  | [], _, hL, _ => hL
  | M :: rest, _, hL, hLs =>
    econn_series hL (econn_seriesList rest M (hLs M List.mem_cons_self)
      fun X hX => hLs X (List.mem_cons_of_mem _ hX))

theorem IsLetter.econn {X : TTG} (h : IsLetter X) : EConn X := by
  refine IsLetter.rec (motive_1 := fun X _ => EConn X) (motive_2 := fun X _ => EConn X)
    (motive_3 := fun X _ => EConn X) ?_ ?_ ?_ ?_ ?_ h
  · exact econn_K2
  · intro F G Fs hF hG hFs ihF ihG ihFs
    exact econn_parallel ihF
      (econn_parallelList Fs G hG.good ihG (fun Y hY => (hFs Y hY).good) ihFs) hF.good.ne
  · exact econn_K2
  · intro X _ ih
    exact ih
  · intro L Ls _ _ ihL ihLs
    exact econn_seriesList Ls L ihL ihLs

/-- A vertex other than `s` reaches `t` avoiding `s`, and a vertex other than `t` reaches `s` avoiding
`t`. -/
theorem avoid_terminal {X : TTG} (hg : Good X) (hc : EConn X) (v : X.V) :
    (v ≠ X.s → ∃ p : X.G.Walk v X.t, X.s ∉ p.support) ∧
      (v ≠ X.t → ∃ p : X.G.Walk v X.s, X.t ∉ p.support) := by
  classical
  have main : v ≠ X.s ∨ v ≠ X.t → ∃ p : X.G.Walk X.s X.t, p.IsPath ∧ v ∈ p.support := by
    intro hv
    have hw : ∃ u, u ≠ v ∧ X.G.Reachable v u := by
      rcases hv with hv | hv
      · exact ⟨X.s, hv.symm, (hc v).symm⟩
      · exact ⟨X.t, hv.symm, (hc v).symm.trans hg.reach⟩
    obtain ⟨u, hu, ⟨q⟩⟩ := hw
    cases q with
    | nil => exact absurd rfl hu
    | cons h _ =>
      obtain ⟨p, hp, he⟩ := hg.edges _ (X.G.mem_edgeSet.mpr h)
      exact ⟨p, hp, p.fst_mem_support_of_mem_edges he⟩
  have split : ∀ (p : X.G.Walk X.s X.t), p.IsPath → ∀ (hm : v ∈ p.support) (x : X.V),
      x ∈ (p.takeUntil v hm).support → x ∈ (p.dropUntil v hm).support → x = v := by
    intro p hp hm x h1 h2
    by_contra hx
    have hn := hp.support_nodup
    have e := congrArg Walk.support (p.take_spec hm)
    rw [Walk.support_append] at e
    rw [← e] at hn
    rw [Walk.mem_support_iff] at h2
    rcases h2 with h2 | h2
    · exact hx h2
    · exact (List.nodup_append.mp hn).2.2 _ h1 _ h2 rfl
  constructor
  · intro hv
    obtain ⟨p, hp, hm⟩ := main (Or.inl hv)
    exact ⟨p.dropUntil v hm, fun h => hv (split p hp hm X.s (Walk.start_mem_support _) h).symm⟩
  · intro hv
    obtain ⟨p, hp, hm⟩ := main (Or.inr hv)
    refine ⟨(p.takeUntil v hm).reverse, fun h => ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at h
    exact hv (split p hp hm X.t h (Walk.end_mem_support _)).symm

/-- Invariance along a walk mapped by a graph homomorphism. -/
theorem iff_along_walk {V W : Type} {H : SimpleGraph V} {G : SimpleGraph W} (f : H →g G)
    (R P : W → Prop) (hP : ∀ a b, G.Adj a b → R a → R b → (P a ↔ P b)) {a b : V}
    (p : H.Walk a b) (hp : ∀ x ∈ p.support, R (f x)) : P (f a) ↔ P (f b) := by
  induction p with
  | nil => exact Iff.rfl
  | cons h p ih =>
    refine (hP _ _ (f.map_adj h) (hp _ (Walk.start_mem_support _))
      (hp _ (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ p.start_mem_support))).trans
      (ih fun x hx => hp x (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hx))

theorem series_long {A B : TTG} (hA : Good A) (hAc : EConn A) (hB : Good B) (hBc : EConn B) :
    IntConn (series A B) ∧ ¬ (series A B).G.Adj (series A B).s (series A B).t := by
  have ht : (series A B).t = Sum.inr ⟨B.t, hB.ne.symm⟩ := seriesRight_of_ne A B hB.ne.symm
  have hs : ∀ b : B.V, seriesRight A B b ≠ (series A B).s := by
    intro b h
    exact hA.ne (seriesRight_eq_inl (a := A.s) h).2
  constructor
  · intro P hP
    have key : ∀ v, IsInternal (series A B) v → (P v ↔ P (seriesLeftHom A B A.t)) := by
      intro v hv
      rcases v with a | w
      · have has : a ≠ A.s := fun e => hv.1 (by rw [e]; rfl)
        obtain ⟨p, hp⟩ := (avoid_terminal hA hAc a).1 has
        refine iff_along_walk (seriesLeftHom A B) (IsInternal (series A B)) P hP p fun x hx => ?_
        refine ⟨fun e => ?_, fun e => ?_⟩
        · have e' : x = A.s := Sum.inl.inj e
          exact hp (e' ▸ hx)
        · rw [ht] at e
          cases e
      · have hwt : w.1 ≠ B.t := by
          intro e
          apply hv.2
          rw [ht]
          exact congrArg Sum.inr (Subtype.ext e)
        obtain ⟨p, hp⟩ := (avoid_terminal hB hBc w.1).2 hwt
        have h := iff_along_walk (seriesRightHom A B) (IsInternal (series A B)) P hP p
          fun x hx => ⟨hs x, fun e => by
            have e' : x = B.t := seriesRight_injective A B e
            exact hp (e' ▸ hx)⟩
        change P (seriesRight A B w.1) ↔ P (seriesRight A B B.s) at h
        rw [seriesRight_s, seriesRight_of_ne A B w.2] at h
        exact h
    intro a b ha hb h
    exact (key b hb).mpr ((key a ha).mp h)
  · intro h
    rcases (show _ ∨ _ from h) with h | h
    · obtain ⟨_, b, _, _, hb⟩ := imageGraph_adj_elim h
      rw [ht] at hb
      cases hb
    · obtain ⟨a, _, _, ha, _⟩ := imageGraph_adj_elim h
      exact hs a ha

/-- A restricted word of at least two letters has a connected interior and no edge between its
terminals. -/
theorem IsWordR.long {X : TTG} {n : ℕ} (h : IsWordR X n) (hn : 2 ≤ n) :
    IntConn X ∧ ¬ X.G.Adj X.s X.t := by
  cases h with
  | mk L Ls hL hLs =>
    cases Ls with
    | nil => exact absurd hn (by simp)
    | cons M rest =>
      have hL' := hL.toIsLetter
      have hM := (hLs M List.mem_cons_self).toIsLetter
      have hrest : ∀ Y ∈ rest, IsLetter Y := fun Y hY =>
        (hLs Y (List.mem_cons_of_mem _ hY)).toIsLetter
      exact series_long hL'.good hL'.econn
        (good_seriesList rest M hM.good fun Y hY => (hrest Y hY).good)
        (econn_seriesList rest M hM.econn fun Y hY => (hrest Y hY).econn)

theorem IsFactorR.good {X : TTG} (h : IsFactorR X) : Good X := by
  cases h with
  | edge => exact good_K2
  | word _ _ hw _ _ => exact hw.toIsWord.good

/-- A factor with an internal vertex is a long word. -/
theorem IsFactorR.long {X : TTG} (h : IsFactorR X) (v : X.V) (hv : IsInternal X v) :
    IntConn X ∧ ¬ X.G.Adj X.s X.t := by
  cases h with
  | edge =>
    obtain ⟨h1, h2⟩ := hv
    change Bool at v
    change v ≠ false at h1
    change v ≠ true at h2
    cases v
    · exact absurd rfl h1
    · exact absurd rfl h2
  | word _ n hw hn _ => exact hw.long (Nat.le_trans (by decide) hn)

end GaussEq

end
