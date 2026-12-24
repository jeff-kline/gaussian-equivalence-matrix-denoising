module

public import GaussEq.TwoTerminal

/-!
# Walks and paths in series and parallel compositions

Helper API for the structural facts of `GaussEq.Letters`.
-/

@[expose] public section

namespace GaussEq

open SimpleGraph

/-- Distinct, connected terminals and every edge on a simple terminal-to-terminal path. -/
structure Good (X : TTG) : Prop where
  ne : X.s ≠ X.t
  reach : X.G.Reachable X.s X.t
  edges : ∀ e ∈ X.G.edgeSet, ∃ p : X.G.Walk X.s X.t, p.IsPath ∧ e ∈ p.edges

theorem imageGraph_adj_elim {V W : Type} {f : V → W} {G : SimpleGraph V} {x y : W}
    (h : (imageGraph f G).Adj x y) : ∃ a b, G.Adj a b ∧ f a = x ∧ f b = y := by
  rw [imageGraph, fromRel_adj] at h
  rcases h.2 with h' | ⟨a, b, hab, ha, hb⟩
  · exact h'
  · exact ⟨b, a, hab.symm, hb, ha⟩

theorem imageGraph_adj_intro {V W : Type} {f : V → W} {G : SimpleGraph V} (hf : Function.Injective f)
    {a b : V} (h : G.Adj a b) : (imageGraph f G).Adj (f a) (f b) := by
  rw [imageGraph, fromRel_adj]
  exact ⟨fun e => h.ne (hf e), Or.inl ⟨a, b, h, rfl, rfl⟩⟩

theorem seriesRight_s (A B : TTG) : seriesRight A B B.s = Sum.inl A.t := dite_eq_left rfl

theorem seriesRight_of_ne (A B : TTG) {v : B.V} (h : v ≠ B.s) :
    seriesRight A B v = Sum.inr ⟨v, h⟩ := dite_eq_right h

theorem seriesRight_eq_inl {A B : TTG} {b : B.V} {a : A.V} (h : seriesRight A B b = Sum.inl a) :
    b = B.s ∧ a = A.t := by
  by_cases hb : b = B.s
  · rw [hb, seriesRight_s] at h
    exact ⟨hb, (Sum.inl.inj h).symm⟩
  · rw [seriesRight_of_ne A B hb] at h
    cases h

theorem seriesRight_injective (A B : TTG) : Function.Injective (seriesRight A B) := by
  intro v w h
  by_cases hv : v = B.s
  · rw [hv, seriesRight_s] at h
    rw [hv, (seriesRight_eq_inl h.symm).1]
  · rw [seriesRight_of_ne A B hv] at h
    by_cases hw : w = B.s
    · rw [hw, seriesRight_s] at h
      cases h
    · rw [seriesRight_of_ne A B hw] at h
      exact congrArg Subtype.val (Sum.inr.inj h)

theorem parallelRight_s (A B : TTG) : parallelRight A B B.s = Sum.inl A.s := dite_eq_left rfl

theorem parallelRight_t (A B : TTG) (h : B.s ≠ B.t) : parallelRight A B B.t = Sum.inl A.t := by
  rw [parallelRight, dite_eq_right h.symm, dite_eq_left rfl]

theorem parallelRight_eq_inl {A B : TTG} {b : B.V} {a : A.V} (h : parallelRight A B b = Sum.inl a) :
    (b = B.s ∧ a = A.s) ∨ (b = B.t ∧ a = A.t) := by
  by_cases h1 : b = B.s
  · rw [parallelRight, dite_eq_left h1] at h
    exact Or.inl ⟨h1, (Sum.inl.inj h).symm⟩
  · by_cases h2 : b = B.t
    · rw [parallelRight, dite_eq_right h1, dite_eq_left h2] at h
      exact Or.inr ⟨h2, (Sum.inl.inj h).symm⟩
    · rw [parallelRight, dite_eq_right h1, dite_eq_right h2] at h
      cases h

theorem parallelRight_injective (A B : TTG) (hA : A.s ≠ A.t) :
    Function.Injective (parallelRight A B) := by
  classical
  let g : A.V ⊕ {w : B.V // w ≠ B.s ∧ w ≠ B.t} → B.V :=
    Sum.elim (fun a => if a = A.s then B.s else B.t) Subtype.val
  have hg : ∀ v, g (parallelRight A B v) = v := by
    intro v
    by_cases h1 : v = B.s
    · rw [h1, parallelRight_s]
      simp [g]
    · by_cases h2 : v = B.t
      · rw [parallelRight, dite_eq_right h1, dite_eq_left h2, h2]
        simp [g, hA.symm]
      · rw [parallelRight, dite_eq_right h1, dite_eq_right h2]
        rfl
  exact Function.LeftInverse.injective hg

noncomputable def seriesLeftHom (A B : TTG) : A.G →g (series A B).G where
  toFun a := (Sum.inl a : A.V ⊕ {w : B.V // w ≠ B.s})
  map_rel' h := Or.inl (imageGraph_adj_intro Sum.inl_injective h)

noncomputable def seriesRightHom (A B : TTG) : B.G →g (series A B).G where
  toFun := seriesRight A B
  map_rel' h := Or.inr (imageGraph_adj_intro (seriesRight_injective A B) h)

noncomputable def parallelLeftHom (A B : TTG) : A.G →g (parallel A B).G where
  toFun a := (Sum.inl a : A.V ⊕ {w : B.V // w ≠ B.s ∧ w ≠ B.t})
  map_rel' h := Or.inl (imageGraph_adj_intro Sum.inl_injective h)

noncomputable def parallelRightHom (A B : TTG) (hA : A.s ≠ A.t) : B.G →g (parallel A B).G where
  toFun := parallelRight A B
  map_rel' h := Or.inr (imageGraph_adj_intro (parallelRight_injective A B hA) h)

/-- Concatenation of terminal walks in a series composition. -/
noncomputable def seriesWalk {A B : TTG} (p : A.G.Walk A.s A.t) (q : B.G.Walk B.s B.t) :
    (series A B).G.Walk (series A B).s (series A B).t :=
  (p.map (seriesLeftHom A B)).append ((q.map (seriesRightHom A B)).copy
    (seriesRight_s A B : seriesRightHom A B B.s = seriesLeftHom A B A.t) rfl)

theorem support_seriesWalk {A B : TTG} (p : A.G.Walk A.s A.t) (q : B.G.Walk B.s B.t) :
    (seriesWalk p q).support =
      p.support.map (seriesLeftHom A B) ++ q.support.tail.map (seriesRightHom A B) := by
  refine (Walk.support_append _ _).trans ?_
  erw [Walk.support_copy, Walk.support_map, Walk.support_map, List.map_tail]
  rfl

theorem edges_seriesWalk {A B : TTG} (p : A.G.Walk A.s A.t) (q : B.G.Walk B.s B.t) :
    (seriesWalk p q).edges =
      p.edges.map (Sym2.map (seriesLeftHom A B)) ++ q.edges.map (Sym2.map (seriesRightHom A B)) := by
  refine (Walk.edges_append _ _).trans ?_
  erw [Walk.edges_copy, Walk.edges_map, Walk.edges_map]
  rfl

theorem start_notMem_tail {V : Type} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (h : p.support.Nodup) : u ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons _ r =>
    rw [Walk.support_cons] at h
    exact (List.nodup_cons.mp h).1

theorem isPath_seriesWalk {A B : TTG} {p : A.G.Walk A.s A.t} {q : B.G.Walk B.s B.t}
    (hp : p.IsPath) (hq : q.IsPath) : (seriesWalk p q).IsPath := by
  rw [Walk.isPath_def, support_seriesWalk]
  have hL : Function.Injective (seriesLeftHom A B) := fun _ _ h => Sum.inl.inj h
  have hR : Function.Injective (seriesRightHom A B) := seriesRight_injective A B
  refine List.nodup_append.mpr ⟨hp.support_nodup.map hL, hq.support_nodup.tail.map hR, ?_⟩
  intro x hx y hy hxy
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  have hbs : b = B.s := (seriesRight_eq_inl (a := a) hxy.symm).1
  rw [hbs] at hb
  exact start_notMem_tail q hq.support_nodup hb

theorem good_series {A B : TTG} (hA : Good A) (hB : Good B) : Good (series A B) := by
  obtain ⟨p₀, hp₀⟩ := hA.reach.exists_isPath
  obtain ⟨q₀, hq₀⟩ := hB.reach.exists_isPath
  refine ⟨?_, ⟨seriesWalk p₀ q₀⟩, ?_⟩
  · intro h
    have h' : seriesRight A B B.t = Sum.inl A.s := h.symm
    exact hB.ne (seriesRight_eq_inl h').1.symm
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rcases (show _ ∨ _ from he) with h | h
      · obtain ⟨a, b, hab, rfl, rfl⟩ := imageGraph_adj_elim h
        obtain ⟨p, hp, hpe⟩ := hA.edges s(a, b) hab
        refine ⟨seriesWalk p q₀, isPath_seriesWalk hp hq₀, ?_⟩
        rw [edges_seriesWalk]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hpe, rfl⟩)
      · obtain ⟨a, b, hab, rfl, rfl⟩ := imageGraph_adj_elim h
        obtain ⟨q, hq, hqe⟩ := hB.edges s(a, b) hab
        refine ⟨seriesWalk p₀ q, isPath_seriesWalk hp₀ hq, ?_⟩
        rw [edges_seriesWalk]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hqe, rfl⟩)

/-- A terminal walk of the first part, seen in the parallel composition. -/
noncomputable def parallelWalkLeft {A B : TTG} (p : A.G.Walk A.s A.t) :
    (parallel A B).G.Walk (parallel A B).s (parallel A B).t :=
  p.map (parallelLeftHom A B)

/-- A terminal walk of the second part, seen in the parallel composition. -/
noncomputable def parallelWalkRight {A B : TTG} (hA : A.s ≠ A.t) (hB : B.s ≠ B.t)
    (q : B.G.Walk B.s B.t) : (parallel A B).G.Walk (parallel A B).s (parallel A B).t :=
  (q.map (parallelRightHom A B hA)).copy (parallelRight_s A B) (parallelRight_t A B hB)

theorem good_parallel {A B : TTG} (hA : Good A) (hB : Good B) : Good (parallel A B) := by
  obtain ⟨p₀⟩ := hA.reach
  refine ⟨fun h => hA.ne (Sum.inl.inj h), ⟨parallelWalkLeft p₀⟩, ?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    rcases (show _ ∨ _ from he) with h | h
    · obtain ⟨a, b, hab, rfl, rfl⟩ := imageGraph_adj_elim h
      obtain ⟨p, hp, hpe⟩ := hA.edges s(a, b) hab
      have hL : Function.Injective (parallelLeftHom A B) := fun _ _ h => Sum.inl.inj h
      refine ⟨parallelWalkLeft p, Walk.IsPath.map hL hp, ?_⟩
      unfold parallelWalkLeft
      erw [Walk.edges_map]
      exact List.mem_map.mpr ⟨_, hpe, rfl⟩
    · obtain ⟨a, b, hab, rfl, rfl⟩ := imageGraph_adj_elim h
      obtain ⟨q, hq, hqe⟩ := hB.edges s(a, b) hab
      have hR : Function.Injective (parallelRightHom A B hA.ne) :=
        parallelRight_injective A B hA.ne
      refine ⟨parallelWalkRight hA.ne hB.ne q, ?_, ?_⟩
      · unfold parallelWalkRight
        erw [Walk.isPath_copy]
        exact Walk.IsPath.map hR hq
      · unfold parallelWalkRight
        erw [Walk.edges_copy, Walk.edges_map]
        exact List.mem_map.mpr ⟨_, hqe, rfl⟩

theorem good_K2 : Good K2 := by
  have hadj : K2.G.Adj K2.s K2.t := by
    change (⊤ : SimpleGraph Bool).Adj false true
    simp
  refine ⟨hadj.ne, hadj.reachable, ?_⟩
  intro e he
  refine ⟨Walk.cons hadj Walk.nil, ?_, ?_⟩
  · simpa using hadj.ne
  · induction e using Sym2.ind with
    | _ x y =>
      change Bool at x y
      change (⊤ : SimpleGraph Bool).Adj x y at he
      change s(x, y) ∈ [s(false, true)]
      revert he
      cases x <;> cases y <;> simp

theorem good_parallelList :
    ∀ (Fs : List TTG) (F : TTG), Good F → (∀ X ∈ Fs, Good X) → Good (parallelList F Fs)
  | [], _, hF, _ => hF
  | G :: rest, _, hF, hFs =>
    good_parallel hF (good_parallelList rest G (hFs G List.mem_cons_self)
      fun X hX => hFs X (List.mem_cons_of_mem _ hX))

theorem good_seriesList :
    ∀ (Ls : List TTG) (L : TTG), Good L → (∀ X ∈ Ls, Good X) → Good (seriesList L Ls)
  | [], _, hL, _ => hL
  | M :: rest, _, hL, hLs =>
    good_series hL (good_seriesList rest M (hLs M List.mem_cons_self)
      fun X hX => hLs X (List.mem_cons_of_mem _ hX))

/-- An internal vertex of a parallel composition is avoided by some terminal walk. -/
theorem parallel_avoid {A B : TTG} (hA : Good A) (hB : Good B) (v : (parallel A B).V)
    (hs : v ≠ (parallel A B).s) (ht : v ≠ (parallel A B).t) :
    ∃ p : (parallel A B).G.Walk (parallel A B).s (parallel A B).t, v ∉ p.support := by
  obtain ⟨p⟩ := hA.reach
  obtain ⟨q⟩ := hB.reach
  rcases v with a | w
  · refine ⟨parallelWalkRight hA.ne hB.ne q, fun h => ?_⟩
    unfold parallelWalkRight at h
    erw [Walk.support_copy, Walk.support_map] at h
    obtain ⟨b, _, hb⟩ := List.mem_map.mp h
    rcases parallelRight_eq_inl (a := a) hb with ⟨_, e⟩ | ⟨_, e⟩
    · exact hs (by rw [e]; rfl)
    · exact ht (by rw [e]; rfl)
  · refine ⟨parallelWalkLeft p, fun h => ?_⟩
    unfold parallelWalkLeft at h
    erw [Walk.support_map] at h
    obtain ⟨a, _, ha⟩ := List.mem_map.mp h
    cases ha

/-- A vertex of the first part other than the glued one is avoided along a walk avoiding it there. -/
theorem series_avoid_left {A B : TTG} (p : A.G.Walk A.s A.t) (q : B.G.Walk B.s B.t) {a : A.V}
    (hp : a ∉ p.support) (hat : a ≠ A.t) :
    (Sum.inl a : A.V ⊕ {w : B.V // w ≠ B.s}) ∉ (seriesWalk p q).support := by
  intro h
  rw [support_seriesWalk] at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨a', ha', e⟩ := List.mem_map.mp h
    have e' : a' = a := Sum.inl.inj e
    exact hp (e' ▸ ha')
  · obtain ⟨b, _, e⟩ := List.mem_map.mp h
    exact hat (seriesRight_eq_inl (a := a) e).2

/-- Every walk from the first part to the outside of it passes through the glued vertex. -/
theorem series_through {A B : TTG} {x y : (series A B).V} (p : (series A B).G.Walk x y) :
    (∃ a : A.V, x = seriesLeftHom A B a) → (∀ a : A.V, y ≠ seriesLeftHom A B a) →
      seriesLeftHom A B A.t ∈ p.support := by
  induction p with
  | nil =>
    rintro ⟨a, ha⟩ hy
    exact absurd ha (hy a)
  | @cons x z y h p ih =>
    rintro ⟨a, rfl⟩ hy
    rw [Walk.support_cons]
    rcases z with c | c
    · exact List.mem_cons_of_mem _ (ih ⟨c, rfl⟩ hy)
    · rcases (show _ ∨ _ from h) with h | h
      · obtain ⟨_, _, _, _, hb⟩ := imageGraph_adj_elim h
        cases hb
      · obtain ⟨_, _, _, ha, _⟩ := imageGraph_adj_elim h
        have e : a = A.t := (seriesRight_eq_inl (a := a) ha).2
        rw [e]
        exact List.mem_cons_self

/-- Collapse the first part of a series composition onto `B.s`. -/
def seriesRetract (A B : TTG) : A.V ⊕ {w : B.V // w ≠ B.s} → B.V :=
  Sum.elim (fun _ => B.s) Subtype.val

theorem seriesRetract_right (A B : TTG) (b : B.V) : seriesRetract A B (seriesRight A B b) = b := by
  by_cases h : b = B.s
  · rw [h, seriesRight_s]
    rfl
  · rw [seriesRight_of_ne A B h]
    rfl

theorem series_adj_retract {A B : TTG} {x y : (series A B).V} (h : (series A B).G.Adj x y) :
    seriesRetract A B x = seriesRetract A B y ∨
      B.G.Adj (seriesRetract A B x) (seriesRetract A B y) := by
  rcases (show _ ∨ _ from h) with h | h
  · obtain ⟨a, b, _, rfl, rfl⟩ := imageGraph_adj_elim h
    exact Or.inl rfl
  · obtain ⟨a, b, hab, rfl, rfl⟩ := imageGraph_adj_elim h
    rw [seriesRetract_right, seriesRetract_right]
    exact Or.inr hab

theorem series_project {A B : TTG} {x y : (series A B).V} (p : (series A B).G.Walk x y) :
    ∃ q : B.G.Walk (seriesRetract A B x) (seriesRetract A B y),
      ∀ w ∈ q.support, ∃ u ∈ p.support, seriesRetract A B u = w := by
  induction p with
  | @nil x =>
    refine ⟨Walk.nil, fun w hw => ⟨x, by simp, ?_⟩⟩
    rw [Walk.support_nil, List.mem_singleton] at hw
    exact hw.symm
  | @cons x z y h p ih =>
    obtain ⟨q, hq⟩ := ih
    have step : ∀ w ∈ q.support, ∃ u ∈ (Walk.cons h p).support, seriesRetract A B u = w := by
      intro w hw
      obtain ⟨u, hu, e⟩ := hq w hw
      exact ⟨u, by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hu, e⟩
    rcases series_adj_retract h with e | e
    · refine ⟨q.copy e.symm rfl, fun w hw => ?_⟩
      rw [Walk.support_copy] at hw
      exact step w hw
    · refine ⟨Walk.cons e q, fun w hw => ?_⟩
      rw [Walk.support_cons] at hw
      rcases List.mem_cons.mp hw with hw | hw
      · exact ⟨x, by simp, hw.symm⟩
      · exact step w hw

/-- A vertex of the second part separates the composite terminals iff it separates its own. -/
theorem series_sep_right_iff {A B : TTG} (hA : Good A) (hB : Good B) {w : B.V} (hw : w ≠ B.s) :
    (∀ p : (series A B).G.Walk (series A B).s (series A B).t, seriesRight A B w ∈ p.support) ↔
      ∀ q : B.G.Walk B.s B.t, w ∈ q.support := by
  constructor
  · intro h q
    obtain ⟨p⟩ := hA.reach
    have h' := h (seriesWalk p q)
    rw [support_seriesWalk] at h'
    rcases List.mem_append.mp h' with h1 | h1
    · obtain ⟨a, _, e⟩ := List.mem_map.mp h1
      exact absurd (seriesRight_eq_inl (a := a) e.symm).1 hw
    · obtain ⟨b, hb, e⟩ := List.mem_map.mp h1
      have e' : b = w := seriesRight_injective A B e
      exact e' ▸ List.mem_of_mem_tail hb
  · intro h p
    obtain ⟨q, hq⟩ := series_project p
    have hs : seriesRetract A B (series A B).s = B.s := rfl
    have ht : seriesRetract A B (series A B).t = B.t := seriesRetract_right A B B.t
    have hwq := h (q.copy hs ht)
    rw [Walk.support_copy] at hwq
    obtain ⟨u, hu, e⟩ := hq w hwq
    have hu' : u = seriesRight A B w := by
      rcases u with a | c
      · exact absurd e.symm hw
      · rw [seriesRight_of_ne A B hw]
        exact congrArg Sum.inr (Subtype.ext e)
    exact hu' ▸ hu

end GaussEq

end
