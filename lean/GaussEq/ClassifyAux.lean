module

public import GaussEq.Overlap
public import GaussEq.Recovery

/-!
# Helpers for the classification of overlaps with one survivor

Connectivity of letters, walks in a letter avoiding a terminal, and the image of an edge-preserving
embedding of a letter into a word in which every vertex but one has all its edges covered.
-/

@[expose] public section

namespace GaussEq

open SimpleGraph

/-- Every vertex is reachable from `s`. -/
def Conn (X : TTG) : Prop := ∀ v, X.G.Reachable X.s v

theorem conn_K2 : Conn K2 := by
  intro v
  have hadj : K2.G.Adj K2.s K2.t := by
    change (⊤ : SimpleGraph Bool).Adj false true
    simp
  change Bool at v
  cases v
  · exact Reachable.refl _
  · exact hadj.reachable

theorem conn_series {A B : TTG} (hA : Conn A) (hB : Conn B) : Conn (series A B) := by
  rintro (a | ⟨w, hw⟩)
  · exact (hA a).map (seriesLeftHom A B)
  · have h1 : (series A B).G.Reachable (series A B).s (seriesLeftHom A B A.t) :=
      (hA A.t).map (seriesLeftHom A B)
    have h2 : (series A B).G.Reachable (seriesRightHom A B B.s) (seriesRightHom A B w) :=
      (hB w).map (seriesRightHom A B)
    have e1 : seriesRightHom A B B.s = seriesLeftHom A B A.t := seriesRight_s A B
    have e2 : seriesRightHom A B w = Sum.inr ⟨w, hw⟩ := seriesRight_of_ne A B hw
    rw [e1, e2] at h2
    exact h1.trans h2

theorem conn_parallel {A B : TTG} (hne : A.s ≠ A.t) (hA : Conn A) (hB : Conn B) :
    Conn (parallel A B) := by
  rintro (a | ⟨w, hw⟩)
  · exact (hA a).map (parallelLeftHom A B)
  · have h2 : (parallel A B).G.Reachable (parallelRightHom A B hne B.s)
        (parallelRightHom A B hne w) := (hB w).map (parallelRightHom A B hne)
    have e1 : parallelRightHom A B hne B.s = (parallel A B).s := parallelRight_s A B
    have e2 : parallelRightHom A B hne w = Sum.inr ⟨w, hw⟩ := by
      change parallelRight A B w = _
      rw [parallelRight, dite_eq_right hw.1, dite_eq_right hw.2]
      rfl
    rw [e1, e2] at h2
    exact h2

theorem conn_parallelList :
    ∀ (Fs : List TTG) (F : TTG), Good F → Conn F → (∀ X ∈ Fs, Good X ∧ Conn X) →
      Conn (parallelList F Fs)
  | [], _, _, hF, _ => hF
  | G :: rest, _, hFg, hF, hFs =>
    conn_parallel hFg.ne hF (conn_parallelList rest G (hFs G List.mem_cons_self).1
      (hFs G List.mem_cons_self).2 fun X hX => hFs X (List.mem_cons_of_mem _ hX))

theorem conn_seriesList :
    ∀ (Ls : List TTG) (L : TTG), Conn L → (∀ X ∈ Ls, Conn X) → Conn (seriesList L Ls)
  | [], _, hL, _ => hL
  | M :: rest, _, hL, hLs =>
    conn_series hL (conn_seriesList rest M (hLs M List.mem_cons_self)
      fun X hX => hLs X (List.mem_cons_of_mem _ hX))

theorem IsLetter.conn {X : TTG} (h : IsLetter X) : Conn X := by
  refine (IsLetter.rec (motive_1 := fun X _ => Good X ∧ Conn X)
    (motive_2 := fun X _ => Good X ∧ Conn X)
    (motive_3 := fun X _ => Good X ∧ Conn X) ?_ ?_ ?_ ?_ ?_ h).2
  · exact ⟨good_K2, conn_K2⟩
  · intro F G Fs _ _ _ ihF ihG ihFs
    have hg := good_parallelList Fs G ihG.1 fun X hX => (ihFs X hX).1
    exact ⟨good_parallel ihF.1 hg,
      conn_parallel ihF.1.ne ihF.2 (conn_parallelList Fs G ihG.1 ihG.2 ihFs)⟩
  · exact ⟨good_K2, conn_K2⟩
  · intro X _ ih
    exact ih
  · intro L Ls _ _ ihL ihLs
    exact ⟨good_seriesList Ls L ihL.1 fun X hX => (ihLs X hX).1,
      conn_seriesList Ls L ihL.2 fun X hX => (ihLs X hX).2⟩

/-- A vertex other than `s` has a neighbour. -/
theorem Conn.exists_adj {X : TTG} (h : Conn X) {v : X.V} (hv : v ≠ X.s) : ∃ w, X.G.Adj v w := by
  obtain ⟨p⟩ := (h v).symm
  cases p with
  | nil => exact absurd rfl hv
  | cons hadj _ => exact ⟨_, hadj⟩

/-- A vertex other than `t` is reached from `s` without visiting `t`. -/
theorem walk_avoid_t {X : TTG} (hg : Good X) (hc : Conn X) {x : X.V} (hx : x ≠ X.t) :
    ∃ q : X.G.Walk X.s x, X.t ∉ q.support := by
  classical
  by_cases hs : x = X.s
  · subst hs
    refine ⟨Walk.nil, fun h => ?_⟩
    rw [Walk.support_nil, List.mem_singleton] at h
    exact hx h.symm
  · obtain ⟨y, hxy⟩ := hc.exists_adj hs
    obtain ⟨p, hp, he⟩ := hg.edges s(x, y) hxy
    have hmem : x ∈ p.support := p.fst_mem_support_of_mem_edges he
    exact ⟨p.takeUntil x hmem, Walk.endpoint_notMem_support_takeUntil hp hmem hx.symm⟩

/-- A vertex other than `s` reaches `t` without visiting `s`. -/
theorem walk_avoid_s {X : TTG} (hg : Good X) (hc : Conn X) {x : X.V} (hx : x ≠ X.s) :
    ∃ q : X.G.Walk x X.t, X.s ∉ q.support := by
  classical
  obtain ⟨y, hxy⟩ := hc.exists_adj hx
  obtain ⟨p, hp, he⟩ := hg.edges s(x, y) hxy
  have hmem : x ∈ p.reverse.support := by
    rw [Walk.support_reverse, List.mem_reverse]
    exact p.fst_mem_support_of_mem_edges he
  refine ⟨(p.reverse.takeUntil x hmem).reverse, fun h => ?_⟩
  rw [Walk.support_reverse, List.mem_reverse] at h
  exact Walk.endpoint_notMem_support_takeUntil hp.reverse hmem hx.symm h

theorem series_adj_left {A B : TTG} {x y : A.V}
    (h : (series A B).G.Adj (seriesLeftHom A B x) (seriesLeftHom A B y)) : A.G.Adj x y := by
  rcases (show _ ∨ _ from h) with h | h
  · obtain ⟨a, b, hab, ha, hb⟩ := imageGraph_adj_elim h
    have ea : a = x := Sum.inl.inj ha
    have eb : b = y := Sum.inl.inj hb
    rw [← ea, ← eb]
    exact hab
  · obtain ⟨a, b, hab, ha, hb⟩ := imageGraph_adj_elim h
    have ea := (seriesRight_eq_inl (a := x) ha).1
    have eb := (seriesRight_eq_inl (a := y) hb).1
    exact absurd (ea.trans eb.symm) hab.ne

/-- If every `P`-edge at the image of a vertex other than `B.s` comes from `B`, then the image of `f` is
closed along walks that avoid `f B.s`. -/
theorem range_closed {B P : TTG} (f : B.V → P.V)
    (back : ∀ v, v ≠ B.s → ∀ w, P.G.Adj (f v) w → ∃ b, w = f b ∧ B.G.Adj v b)
    {x y : P.V} (p : P.G.Walk x y) :
    f B.s ∉ p.support → x ∈ Set.range f → y ∈ Set.range f := by
  induction p with
  | nil => exact fun _ h => h
  | @cons x z y h p ih =>
    rw [Walk.support_cons, List.mem_cons, not_or]
    rintro ⟨h1, h2⟩ ⟨v, rfl⟩
    have hv : v ≠ B.s := fun e => h1 (by rw [e])
    obtain ⟨b, hb, _⟩ := back v hv z h
    exact ih h2 ⟨b, hb.symm⟩

/-- The image is all of a one-letter word, with `B.s` sent to `t`. -/
theorem cancel_letter {B L : TTG} (hL : IsLetter L) (hBne : B.s ≠ B.t) (f : B.V → L.V)
    (inj : Function.Injective f) (ft : f B.t = L.s) (tne : ∀ v, v ≠ B.s → f v ≠ L.t)
    (back : ∀ v, v ≠ B.s → ∀ w, L.G.Adj (f v) w → ∃ b, w = f b ∧ B.G.Adj v b) :
    (∀ y, y ∈ Set.range f) ∧ f B.s = L.t := by
  have hu : f B.s = L.t := by
    by_contra hne
    have hs : f B.s ≠ L.s := fun e => hBne (inj (e.trans ft.symm))
    refine hL.not_separates (f B.s) ⟨hs, hne⟩ fun p => ?_
    by_contra hp
    obtain ⟨v, hv⟩ := range_closed f back p hp ⟨B.t, ft⟩
    by_cases e : v = B.s
    · exact hne (by rw [← e]; exact hv)
    · exact tne v e hv
  refine ⟨fun y => ?_, hu⟩
  by_cases hy : y = L.t
  · exact ⟨B.s, by rw [hu, hy]⟩
  · obtain ⟨q, hq⟩ := walk_avoid_t hL.good hL.conn hy
    exact range_closed f back q (by rw [hu]; exact hq) ⟨B.t, ft⟩

/-- In a word of at least two letters, the image is the first letter, with `B.s` sent to the first
join. -/
theorem cancel_series {B A W : TTG} (hB : IsLetter B) (hA : IsLetter A) (hW : IsWord W)
    (f : B.V → (series A W).V) (inj : Function.Injective f) (ft : f B.t = (series A W).s)
    (tne : ∀ v, v ≠ B.s → f v ≠ (series A W).t)
    (hom : ∀ a b, B.G.Adj a b → (series A W).G.Adj (f a) (f b))
    (back : ∀ v, v ≠ B.s → ∀ w, (series A W).G.Adj (f v) w → ∃ b, w = f b ∧ B.G.Adj v b) :
    (∀ v, ∃ a, f v = seriesLeftHom A W a) ∧ (∀ a, seriesLeftHom A W a ∈ Set.range f) ∧
      f B.s = seriesLeftHom A W A.t := by
  let F : B.G →g (series A W).G := ⟨f, fun h => hom _ _ h⟩
  have hj := (series_separating_iff hA.good hW.good hA.not_separates
    (seriesLeftHom A W A.t)).mpr (Or.inl rfl)
  have hu : f B.s = seriesLeftHom A W A.t := by
    by_contra hne
    have hthr : ∀ p : (series A W).G.Walk (series A W).s (f B.s),
        seriesLeftHom A W A.t ∈ p.support := by
      by_cases hut : f B.s = (series A W).t
      · intro p
        have h := hj.2 (p.copy rfl hut)
        rwa [Walk.support_copy] at h
      · have usep : Separates (series A W) (f B.s) := by
          intro p
          by_contra hp
          obtain ⟨v, hv⟩ := range_closed f back p hp ⟨B.t, ft⟩
          by_cases e : v = B.s
          · exact hut (by rw [← e]; exact hv)
          · exact tne v e hv
        have uint : IsInternal (series A W) (f B.s) :=
          ⟨fun e => hB.good.ne (inj (e.trans ft.symm)), hut⟩
        exact (first_letter_recovered A W hA hW).1 _ uint usep hne
    obtain ⟨w0⟩ := hB.good.reach.symm
    have h1 := hthr ((w0.map F).copy ft rfl)
    rw [Walk.support_copy, Walk.support_map] at h1
    obtain ⟨v, _, hv⟩ := List.mem_map.mp h1
    change f v = seriesLeftHom A W A.t at hv
    have hvt : v ≠ B.t := fun e => hj.1.1 (by rw [← hv, e, ft])
    have hvs : v ≠ B.s := fun e => hne (by rw [← e]; exact hv)
    refine hB.not_separates v ⟨hvs, hvt⟩ fun q => ?_
    by_contra hq
    have h2 := hthr ((q.reverse.map F).copy ft rfl)
    rw [Walk.support_copy, Walk.support_map] at h2
    obtain ⟨v', hv', e⟩ := List.mem_map.mp h2
    have e' : v' = v := inj (e.trans hv.symm)
    rw [e', Walk.support_reverse, List.mem_reverse] at hv'
    exact hq hv'
  refine ⟨fun v => ?_, fun a => ?_, hu⟩
  · by_cases hv : v = B.s
    · exact ⟨A.t, by rw [hv, hu]⟩
    · by_contra hc
      obtain ⟨q, hq⟩ := walk_avoid_s hB.good hB.conn hv
      have h := series_through ((q.map F).copy rfl ft).reverse ⟨A.s, rfl⟩ fun a e => hc ⟨a, e⟩
      rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy, Walk.support_map] at h
      obtain ⟨v', hv', e⟩ := List.mem_map.mp h
      have e' : v' = B.s := inj (e.trans hu.symm)
      exact hq (e' ▸ hv')
  · by_cases ha : a = A.t
    · exact ⟨B.s, by rw [hu, ha]⟩
    · obtain ⟨q, hq⟩ := walk_avoid_t hA.good hA.conn ha
      refine range_closed f back (q.map (seriesLeftHom A W)) (fun h => ?_) ⟨B.t, ft⟩
      erw [Walk.support_map] at h
      obtain ⟨a', ha', e⟩ := List.mem_map.mp h
      have e' : a' = A.t := Sum.inl.inj (e.trans hu)
      exact hq (e' ▸ ha')

end GaussEq

end
