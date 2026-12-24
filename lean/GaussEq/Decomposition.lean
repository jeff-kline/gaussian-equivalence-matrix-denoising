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

open SimpleGraph

/-- The inverse of a terminal-preserving isomorphism. -/
def TTG.Iso.symm {X Y : TTG} (e : TTG.Iso X Y) : TTG.Iso Y X where
  φ := e.φ.symm
  map_s := by rw [← e.map_s]; exact e.φ.symm_apply_apply _
  map_t := by rw [← e.map_t]; exact e.φ.symm_apply_apply _

/-- Terminal-preserving isomorphisms preserve internal separating vertices. -/
theorem TTG.Iso.internal_sep {X Y : TTG} (e : TTG.Iso X Y) {v : X.V}
    (h : IsInternal X v ∧ Separates X v) : IsInternal Y (e.φ v) ∧ Separates Y (e.φ v) := by
  refine ⟨⟨fun c => h.1.1 (e.φ.injective (c.trans e.map_s.symm)),
    fun c => h.1.2 (e.φ.injective (c.trans e.map_t.symm))⟩, fun p => ?_⟩
  have hs : e.φ.symm.toEmbedding.toHom Y.s = X.s := e.symm.map_s
  have ht : e.φ.symm.toEmbedding.toHom Y.t = X.t := e.symm.map_t
  have hv := h.2 ((p.map e.φ.symm.toEmbedding.toHom).copy hs ht)
  erw [Walk.support_copy, Walk.support_map] at hv
  obtain ⟨u, hu, huv⟩ := List.mem_map.mp hv
  have huv' : e.φ.symm u = v := huv
  have e' : e.φ v = u := by rw [← huv']; exact e.φ.apply_symm_apply u
  rw [e']
  exact hu

/-- Every vertex has a neighbour. -/
def NoIsolated (X : TTG) : Prop := ∀ v : X.V, ∃ w, X.G.Adj v w

theorem noIsolated_K2 : NoIsolated K2 := by
  intro v
  change Bool at v
  change ∃ w : Bool, (⊤ : SimpleGraph Bool).Adj v w
  exact ⟨!v, by cases v <;> simp⟩

theorem noIsolated_series {A B : TTG} (hA : NoIsolated A) (hB : NoIsolated B) :
    NoIsolated (series A B) := by
  intro v
  rcases v with a | ⟨w, hw⟩
  · obtain ⟨c, hc⟩ := hA a
    exact ⟨seriesLeftHom A B c, (seriesLeftHom A B).map_adj hc⟩
  · obtain ⟨c, hc⟩ := hB w
    have h : (series A B).G.Adj (seriesRight A B w) (seriesRight A B c) :=
      (seriesRightHom A B).map_adj hc
    rw [seriesRight_of_ne A B hw] at h
    exact ⟨_, h⟩

theorem noIsolated_parallel {A B : TTG} (hne : A.s ≠ A.t) (hA : NoIsolated A)
    (hB : NoIsolated B) : NoIsolated (parallel A B) := by
  intro v
  rcases v with a | ⟨w, hw⟩
  · obtain ⟨c, hc⟩ := hA a
    exact ⟨parallelLeftHom A B c, (parallelLeftHom A B).map_adj hc⟩
  · obtain ⟨c, hc⟩ := hB w
    have h : (parallel A B).G.Adj (parallelRight A B w) (parallelRight A B c) :=
      (parallelRightHom A B hne).map_adj hc
    have e : parallelRight A B w = Sum.inr ⟨w, hw⟩ := by
      rw [parallelRight, dite_eq_right hw.1, dite_eq_right hw.2]
    rw [e] at h
    exact ⟨_, h⟩

theorem noIsolated_parallelList :
    ∀ (Fs : List TTG) (F : TTG), Good F → (∀ X ∈ Fs, Good X) → NoIsolated F →
      (∀ X ∈ Fs, NoIsolated X) → NoIsolated (parallelList F Fs)
  | [], _, _, _, hF, _ => hF
  | G :: rest, _, gF, gFs, hF, hFs =>
    noIsolated_parallel gF.ne hF (noIsolated_parallelList rest G (gFs G List.mem_cons_self)
      (fun X hX => gFs X (List.mem_cons_of_mem _ hX)) (hFs G List.mem_cons_self)
      fun X hX => hFs X (List.mem_cons_of_mem _ hX))

theorem noIsolated_seriesList :
    ∀ (Ls : List TTG) (L : TTG), NoIsolated L → (∀ X ∈ Ls, NoIsolated X) →
      NoIsolated (seriesList L Ls)
  | [], _, hL, _ => hL
  | M :: rest, _, hL, hLs =>
    noIsolated_series hL (noIsolated_seriesList rest M (hLs M List.mem_cons_self)
      fun X hX => hLs X (List.mem_cons_of_mem _ hX))

theorem IsLetter.noIsolated {X : TTG} (h : IsLetter X) : NoIsolated X := by
  refine IsLetter.rec (motive_1 := fun X _ => NoIsolated X) (motive_2 := fun X _ => NoIsolated X)
    (motive_3 := fun X _ => NoIsolated X) ?_ ?_ ?_ ?_ ?_ h
  · exact noIsolated_K2
  · intro F G Fs hF hG hFs ihF ihG ihFs
    exact noIsolated_parallel hF.good.ne ihF
      (noIsolated_parallelList Fs G hG.good (fun Y hY => (hFs Y hY).good) ihG ihFs)
  · exact noIsolated_K2
  · intro X _ ih
    exact ih
  · intro L Ls _ _ ihL ihLs
    exact noIsolated_seriesList Ls L ihL ihLs

/-- Every vertex of a letter lies on a simple terminal-to-terminal path. -/
theorem IsLetter.vertex_on_path {X : TTG} (h : IsLetter X) (v : X.V) :
    ∃ p : X.G.Walk X.s X.t, p.IsPath ∧ v ∈ p.support := by
  obtain ⟨w, hw⟩ := h.noIsolated v
  obtain ⟨p, hp, he⟩ := h.good.edges s(v, w) hw
  exact ⟨p, hp, Walk.fst_mem_support_of_mem_edges p he⟩

/-- The first part of a series composition is an induced subgraph. -/
noncomputable def seriesLeftEmb (A B : TTG) : A.G ↪g (series A B).G where
  toFun := seriesLeftHom A B
  inj' _ _ h := Sum.inl.inj h
  map_rel_iff' := by
    intro a b
    refine ⟨fun h => ?_, fun h => (seriesLeftHom A B).map_adj h⟩
    rcases (show _ ∨ _ from h) with h' | h'
    · obtain ⟨c, d, hcd, hc, hd⟩ := imageGraph_adj_elim h'
      have e1 : c = a := Sum.inl.inj hc
      have e2 : d = b := Sum.inl.inj hd
      exact e1 ▸ e2 ▸ hcd
    · obtain ⟨c, d, hcd, hc, hd⟩ := imageGraph_adj_elim h'
      have e1 : c = B.s := (seriesRight_eq_inl (a := a) hc).1
      have e2 : d = B.s := (seriesRight_eq_inl (a := b) hd).1
      exact absurd (e1.trans e2.symm) hcd.ne

/-- The second part of a series composition is an induced subgraph. -/
noncomputable def seriesRightEmb (A B : TTG) : B.G ↪g (series A B).G where
  toFun := seriesRight A B
  inj' := seriesRight_injective A B
  map_rel_iff' := by
    intro a b
    refine ⟨fun h => ?_, fun h => (seriesRightHom A B).map_adj h⟩
    have h0 : (series A B).G.Adj (seriesRight A B a) (seriesRight A B b) := h
    rcases (show _ ∨ _ from h0) with h' | h'
    · obtain ⟨c, d, _, hc, hd⟩ := imageGraph_adj_elim h'
      have e1 : a = B.s := (seriesRight_eq_inl (a := c) hc.symm).1
      have e2 : b = B.s := (seriesRight_eq_inl (a := d) hd.symm).1
      exact absurd (congrArg (seriesRight A B) (e1.trans e2.symm)) h0.ne
    · obtain ⟨c, d, hcd, hc, hd⟩ := imageGraph_adj_elim h'
      exact seriesRight_injective A B hc ▸ seriesRight_injective A B hd ▸ hcd

/-- An isomorphism of graphs restricts to induced subgraphs that it matches up. -/
theorem restrict_graphIso {V V' W W' : Type} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (φ : H ≃g H') (i : G ↪g H) (i' : G' ↪g H')
    (h : ∀ a, ∃ a', φ (i a) = i' a') (h' : ∀ a', ∃ a, φ.symm (i' a') = i a) :
    ∃ ψ : G ≃g G', ∀ a, i' (ψ a) = φ (i a) := by
  choose α hα using h
  choose β hβ using h'
  have left : ∀ a, β (α a) = a := fun a =>
    i.injective (by rw [← hβ (α a), ← hα a, φ.symm_apply_apply])
  have right : ∀ a', α (β a') = a' := fun a' =>
    i'.injective (by rw [← hα (β a'), ← hβ a', φ.apply_symm_apply])
  have adj : ∀ a b, G'.Adj (α a) (α b) ↔ G.Adj a b := fun a b => by
    rw [← i'.map_adj_iff, ← hα a, ← hα b, φ.map_adj_iff, i.map_adj_iff]
  let E : V ≃ V' := ⟨α, β, left, right⟩
  let ψ : G ≃g G' := ⟨E, fun {a b} => adj a b⟩
  exact ⟨ψ, fun a => (hα a).symm⟩

/-- A walk from the first part all of whose edges are first-part edges stays in the first part. -/
theorem support_left_of_edges {A B : TTG} {x y : (series A B).V}
    (p : (series A B).G.Walk x y) (S : Set (Sym2 A.V)) :
    (∃ a, x = seriesLeftHom A B a) → (∀ e ∈ p.edges, e ∈ Sym2.map (seriesLeftHom A B) '' S) →
      ∀ v ∈ p.support, ∃ a, v = seriesLeftHom A B a := by
  induction p with
  | nil =>
    intro hx _ v hv
    rw [Walk.support_nil, List.mem_singleton] at hv
    rw [hv]
    exact hx
  | @cons x z y h p ih =>
    intro hx he v hv
    rw [Walk.support_cons] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · rw [hv]
      exact hx
    · have hz : ∃ a, z = seriesLeftHom A B a := by
        obtain ⟨d, _, hd⟩ := he s(x, z) (by rw [Walk.edges_cons]; exact List.mem_cons_self)
        have hm : z ∈ Sym2.map (seriesLeftHom A B) d := by
          rw [hd]
          exact Sym2.mem_mk_right _ _
        obtain ⟨a, _, ha⟩ := Sym2.mem_map.mp hm
        exact ⟨a, ha.symm⟩
      exact ih hz (fun e hee => he e (by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ hee))
        v hv

/-- A terminal isomorphism of two words sends the first join to the first join. -/
theorem iso_first_join {A B A' B' : TTG} (hA : IsLetter A) (hB : IsWord B) (hA' : IsLetter A')
    (hB' : IsWord B') (e : TTG.Iso (series A B) (series A' B')) :
    e.φ (seriesLeftHom A B A.t) = seriesLeftHom A' B' A'.t := by
  have hj : IsInternal (series A B) (seriesLeftHom A B A.t) ∧
      Separates (series A B) (seriesLeftHom A B A.t) :=
    (series_separating_iff hA.good hB.good hA.not_separates _).mpr (Or.inl rfl)
  have hj' : IsInternal (series A' B') (seriesLeftHom A' B' A'.t) ∧
      Separates (series A' B') (seriesLeftHom A' B' A'.t) :=
    (series_separating_iff hA'.good hB'.good hA'.not_separates _).mpr (Or.inl rfl)
  have h1 := e.internal_sep hj
  have h2 := e.symm.internal_sep hj'
  by_contra hne
  have hu : e.symm.φ (seriesLeftHom A' B' A'.t) ≠ seriesLeftHom A B A.t := fun c =>
    hne (by rw [← c]; exact e.φ.apply_symm_apply _)
  rcases (series_separating_iff hA.good hB.good hA.not_separates _).mp h2 with
    hc | ⟨w, ⟨⟨hws, _⟩, _⟩, hw⟩
  · exact hu hc
  · obtain ⟨p⟩ := hA.good.reach
    have hs : e.φ.toEmbedding.toHom (seriesLeftHom A B A.s) = (series A' B').s := e.map_s
    have hmem := (first_letter_recovered A' B' hA' hB').1 _ h1.1 h1.2 hne
      (((p.map (seriesLeftHom A B)).map e.φ.toEmbedding.toHom).copy hs rfl)
    erw [Walk.support_copy, Walk.support_map] at hmem
    obtain ⟨x, hx, hxj⟩ := List.mem_map.mp hmem
    erw [Walk.support_map] at hx
    obtain ⟨a, _, hax⟩ := List.mem_map.mp hx
    have hxj' : e.φ x = seriesLeftHom A' B' A'.t := hxj
    have hxa : e.symm.φ (seriesLeftHom A' B' A'.t) = x := by
      rw [← hxj']
      exact e.φ.symm_apply_apply x
    have hfin : seriesRight A B w = seriesLeftHom A B a := hw.trans (hxa.trans hax.symm)
    exact hws (seriesRight_eq_inl (a := a) hfin).1

/-- The isomorphism of two words maps first-letter vertices to first-letter vertices. -/
theorem iso_left_maps {A B A' B' : TTG} (hA : IsLetter A) (hA' : IsLetter A') (hB' : IsWord B')
    (e : TTG.Iso (series A B) (series A' B'))
    (hj : e.φ (seriesLeftHom A B A.t) = seriesLeftHom A' B' A'.t) (a : A.V) :
    ∃ a', e.φ (seriesLeftHom A B a) = seriesLeftHom A' B' a' := by
  obtain ⟨p, hp, ha⟩ := hA.vertex_on_path a
  have hs : e.φ.toEmbedding.toHom (seriesLeftHom A B A.s) = (series A' B').s := e.map_s
  have ht : e.φ.toEmbedding.toHom (seriesLeftHom A B A.t) = seriesLeftHom A' B' A'.t := hj
  obtain ⟨q, hq, hqa⟩ : ∃ q : (series A' B').G.Walk (series A' B').s (seriesLeftHom A' B' A'.t),
      q.IsPath ∧ e.φ (seriesLeftHom A B a) ∈ q.support := by
    refine ⟨((p.map (seriesLeftHom A B)).map e.φ.toEmbedding.toHom).copy hs ht, ?_, ?_⟩
    · have hL : Function.Injective (seriesLeftHom A B) := fun _ _ h => Sum.inl.inj h
      have hφ : Function.Injective e.φ.toEmbedding.toHom := e.φ.injective
      erw [Walk.isPath_copy]
      exact Walk.IsPath.map hφ (Walk.IsPath.map hL hp)
    · erw [Walk.support_copy, Walk.support_map]
      refine List.mem_map.mpr ⟨seriesLeftHom A B a, ?_, rfl⟩
      erw [Walk.support_map]
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
  refine support_left_of_edges q A'.G.edgeSet ⟨A'.s, rfl⟩ (fun d hd => ?_) _ hqa
  exact ((first_letter_recovered A' B' hA' hB').2 d).mp ⟨q, hq, hd⟩

/-- The restrictions of a terminal isomorphism of two words, with their explicit action. -/
theorem iso_split_maps {A B A' B' : TTG} (hA : IsLetter A) (hB : IsWord B) (hA' : IsLetter A')
    (hB' : IsWord B') (e : TTG.Iso (series A B) (series A' B')) :
    ∃ (ψ : TTG.Iso A A') (χ : TTG.Iso B B'),
      (∀ a, e.φ (seriesLeftHom A B a) = seriesLeftHom A' B' (ψ.φ a)) ∧
      ∀ b, e.φ (seriesRight A B b) = seriesRight A' B' (χ.φ b) := by
  have hj := iso_first_join hA hB hA' hB' e
  have hj' : e.symm.φ (seriesLeftHom A' B' A'.t) = seriesLeftHom A B A.t := by
    rw [← hj]
    exact e.φ.symm_apply_apply _
  have hl := iso_left_maps hA hA' hB' e hj
  have hl' := iso_left_maps hA' hA hB e.symm hj'
  have hr : ∀ b, ∃ b', e.φ (seriesRight A B b) = seriesRight A' B' b' := by
    intro b
    by_cases hb : b = B.s
    · refine ⟨B'.s, ?_⟩
      rw [hb, seriesRight_s, seriesRight_s]
      exact hj
    · rcases hx : e.φ (seriesRight A B b) with a' | ⟨w, hw⟩
      · obtain ⟨a, ha⟩ := hl' a'
        have h1 : e.symm.φ (seriesLeftHom A' B' a') = seriesRight A B b := by
          have h0 : e.φ (seriesRight A B b) = seriesLeftHom A' B' a' := hx
          rw [← h0]
          exact e.φ.symm_apply_apply _
        exact absurd (seriesRight_eq_inl (a := a) (h1.symm.trans ha)).1 hb
      · exact ⟨w, (seriesRight_of_ne A' B' hw).symm⟩
  have hr' : ∀ b', ∃ b, e.φ.symm (seriesRight A' B' b') = seriesRight A B b := by
    intro b'
    by_cases hb : b' = B'.s
    · refine ⟨B.s, ?_⟩
      rw [hb, seriesRight_s, seriesRight_s]
      exact hj'
    · rcases hx : e.φ.symm (seriesRight A' B' b') with a | ⟨w, hw⟩
      · obtain ⟨a', ha'⟩ := hl a
        have h1 : e.φ (seriesLeftHom A B a) = seriesRight A' B' b' := by
          have h0 : e.φ.symm (seriesRight A' B' b') = seriesLeftHom A B a := hx
          rw [← h0]
          exact e.φ.apply_symm_apply _
        exact absurd (seriesRight_eq_inl (a := a') (h1.symm.trans ha')).1 hb
      · exact ⟨w, (seriesRight_of_ne A B hw).symm⟩
  obtain ⟨ψ, hψ⟩ := restrict_graphIso e.φ (seriesLeftEmb A B) (seriesLeftEmb A' B') hl hl'
  obtain ⟨χ, hχ⟩ := restrict_graphIso e.φ (seriesRightEmb A B) (seriesRightEmb A' B') hr hr'
  refine ⟨⟨ψ, ?_, ?_⟩, ⟨χ, ?_, ?_⟩, fun a => (hψ a).symm, fun b => (hχ b).symm⟩
  · exact (seriesLeftEmb A' B').injective ((hψ A.s).trans e.map_s)
  · exact (seriesLeftEmb A' B').injective ((hψ A.t).trans hj)
  · refine (seriesRightEmb A' B').injective ((hχ B.s).trans ?_)
    change e.φ (seriesRight A B B.s) = seriesRight A' B' B'.s
    rw [seriesRight_s, seriesRight_s]
    exact hj
  · exact (seriesRightEmb A' B').injective ((hχ B.t).trans e.map_t)

/-- A terminal isomorphism of two words splits into one of the first letters and one of the rest. -/
theorem iso_split {A B A' B' : TTG} (hA : IsLetter A) (hB : IsWord B) (hA' : IsLetter A')
    (hB' : IsWord B') (e : TTG.Iso (series A B) (series A' B')) :
    Nonempty (TTG.Iso A A') ∧ Nonempty (TTG.Iso B B') := by
  obtain ⟨ψ, χ, _⟩ := iso_split_maps hA hB hA' hB' e
  exact ⟨⟨ψ⟩, ⟨χ⟩⟩

/-- **G2c.** The letters of a word, in order, are determined up to terminal-preserving isomorphism. -/
theorem decomposition_unique {L L' : TTG} {Ls Ls' : List TTG}
    (hL : IsLetter L) (hLs : ∀ X ∈ Ls, IsLetter X) (hL' : IsLetter L') (hLs' : ∀ X ∈ Ls', IsLetter X)
    (e : TTG.Iso (seriesList L Ls) (seriesList L' Ls')) :
    Nonempty (TTG.Iso L L') ∧ List.Forall₂ (fun X Y => Nonempty (TTG.Iso X Y)) Ls Ls' := by
  induction Ls generalizing L L' Ls' with
  | nil =>
    cases Ls' with
    | nil => exact ⟨⟨e⟩, List.Forall₂.nil⟩
    | cons M' rest' =>
      have hB' : IsWord (seriesList M' rest') := IsWord.mk M' rest' (hLs' M' List.mem_cons_self)
        fun X hX => hLs' X (List.mem_cons_of_mem _ hX)
      have hj' := (series_separating_iff hL'.good hB'.good hL'.not_separates
        (seriesLeftHom L' _ L'.t)).mpr (Or.inl rfl)
      have h := TTG.Iso.internal_sep (TTG.Iso.symm e) hj'
      exact (hL.not_separates _ h.1 h.2).elim
  | cons M rest ih =>
    have hM : IsLetter M := hLs M List.mem_cons_self
    have hrest : ∀ X ∈ rest, IsLetter X := fun X hX => hLs X (List.mem_cons_of_mem _ hX)
    have hB : IsWord (seriesList M rest) := IsWord.mk M rest hM hrest
    cases Ls' with
    | nil =>
      have hj := (series_separating_iff hL.good hB.good hL.not_separates
        (seriesLeftHom L _ L.t)).mpr (Or.inl rfl)
      have h := TTG.Iso.internal_sep e hj
      exact (hL'.not_separates _ h.1 h.2).elim
    | cons M' rest' =>
      have hM' : IsLetter M' := hLs' M' List.mem_cons_self
      have hrest' : ∀ X ∈ rest', IsLetter X := fun X hX => hLs' X (List.mem_cons_of_mem _ hX)
      have hB' : IsWord (seriesList M' rest') := IsWord.mk M' rest' hM' hrest'
      obtain ⟨hA, ⟨eB⟩⟩ := iso_split hL hB hL' hB' e
      obtain ⟨h1, h2⟩ := ih hM hrest hM' hrest' eB
      exact ⟨hA, List.Forall₂.cons h1 h2⟩

/-- **G2c'.** A terminal-preserving isomorphism of words splits compatibly: it restricts to an isomorphism
of the first letters on the left part and of the remaining words on the right part. Iterated, an
isomorphism (in particular an automorphism) of a word acts separately on each letter, as the paper uses
for `a(word) = ∏ a(letter)`. -/
theorem iso_split_compatible {A B A' B' : TTG} (hA : IsLetter A) (hB : IsWord B) (hA' : IsLetter A')
    (hB' : IsWord B') (e : TTG.Iso (series A B) (series A' B')) :
    ∃ (ψ : TTG.Iso A A') (χ : TTG.Iso B B'),
      (∀ a, e.φ (Sum.inl a) = Sum.inl (ψ.φ a)) ∧
      ∀ b, e.φ (seriesRight A B b) = seriesRight A' B' (χ.φ b) := by
  exact iso_split_maps hA hB hA' hB' e

end GaussEq

end
