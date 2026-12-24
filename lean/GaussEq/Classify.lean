module

public import GaussEq.Overlap
public import GaussEq.ClassifyAux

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

/-- The first letter embeds into the word as an induced subgraph, and only its end has further
neighbours. -/
theorem firstEmb_facts (L : TTG) (Ls : List TTG) (hLs : ∀ X ∈ Ls, Good X) :
    Function.Injective (firstEmb L Ls) ∧ firstEmb L Ls L.s = (seriesList L Ls).s ∧
    (∀ x y, L.G.Adj x y → (seriesList L Ls).G.Adj (firstEmb L Ls x) (firstEmb L Ls y)) ∧
    (∀ x y, (seriesList L Ls).G.Adj (firstEmb L Ls x) (firstEmb L Ls y) → L.G.Adj x y) ∧
    (∀ x, x ≠ L.t → firstEmb L Ls x ≠ (seriesList L Ls).t ∧
      ∀ w, (seriesList L Ls).G.Adj (firstEmb L Ls x) w → ∃ y, w = firstEmb L Ls y ∧ L.G.Adj x y) := by
  cases Ls with
  | nil =>
    exact ⟨fun _ _ h => h, rfl, fun _ _ h => h, fun _ _ h => h,
      fun x hx => ⟨hx, fun w h => ⟨w, rfl, h⟩⟩⟩
  | cons M rest =>
    have hW : Good (seriesList M rest) := good_seriesList rest M (hLs M List.mem_cons_self)
      fun X hX => hLs X (List.mem_cons_of_mem _ hX)
    refine ⟨fun _ _ h => Sum.inl.inj h, rfl,
      fun x y h => (seriesLeftHom L (seriesList M rest)).map_adj h,
      fun x y h => series_adj_left h, fun x hx => ⟨fun e => ?_, fun w h => ?_⟩⟩
    · have e' : seriesRight L (seriesList M rest) (seriesList M rest).t = Sum.inl x := e.symm
      exact hW.ne (seriesRight_eq_inl e').1.symm
    · rcases (show _ ∨ _ from h) with h | h
      · obtain ⟨a, b, hab, ha, hb⟩ := imageGraph_adj_elim h
        have ea : a = x := Sum.inl.inj ha
        exact ⟨b, hb.symm, ea ▸ hab⟩
      · obtain ⟨a, _, _, ha, _⟩ := imageGraph_adj_elim h
        exact absurd (seriesRight_eq_inl (a := x) ha).2 hx

/-- An edge-preserving injection of a letter into a word, covering all edges at the images of the
vertices other than `B.s`, has the first letter as its image. -/
theorem cancel_range {B L : TTG} {Ls : List TTG} (hB : IsLetter B) (hL : IsLetter L)
    (hLs : ∀ X ∈ Ls, IsLetter X) (f : B.V → (seriesList L Ls).V) (inj : Function.Injective f)
    (ft : f B.t = (seriesList L Ls).s) (tne : ∀ v, v ≠ B.s → f v ≠ (seriesList L Ls).t)
    (hom : ∀ a b, B.G.Adj a b → (seriesList L Ls).G.Adj (f a) (f b))
    (back : ∀ v, v ≠ B.s → ∀ w, (seriesList L Ls).G.Adj (f v) w → ∃ b, w = f b ∧ B.G.Adj v b) :
    (∀ v, ∃ x, firstEmb L Ls x = f v) ∧ (∀ x, ∃ v, f v = firstEmb L Ls x) ∧
      f B.s = firstEmb L Ls L.t := by
  cases Ls with
  | nil =>
    have h := cancel_letter (B := B) (L := L) hL hB.good.ne f inj ft tne back
    exact ⟨fun v => ⟨f v, rfl⟩, h.1, h.2⟩
  | cons M rest =>
    have hW : IsWord (seriesList M rest) := IsWord.mk M rest (hLs M List.mem_cons_self)
      fun X hX => hLs X (List.mem_cons_of_mem _ hX)
    have h := cancel_series (B := B) (A := L) (W := seriesList M rest) hB hL hW f inj ft tne hom back
    refine ⟨fun v => ?_, h.2.1, h.2.2⟩
    obtain ⟨a, ha⟩ := h.1 v
    exact ⟨a, ha.symm⟩

/-- **G3b.** An overlap of a restricted letter with a restricted word that has exactly one surviving
shared vertex is a concatenation or a cancellation. -/
theorem Overlap.unique_survivor {C : Type} {B L : TTG} {Ls : List TTG}
    (hB : IsLetterR B) (hL : IsLetterR L) (hLs : ∀ X ∈ Ls, IsLetterR X)
    (O : Overlap B (seriesList L Ls)) (cB : Coloring C B) (cP : Coloring C (seriesList L Ls))
    (h1 : ∃! v, O.Survives cB cP v) :
    IsConcatenation O ∨ IsCancellation O cB cP := by
  obtain ⟨v0, hv0, huniq⟩ := h1
  have hdis : ∀ v, (O.σ v).isSome → v ≠ v0 → O.Disappears cB cP v := fun v hv hne =>
    by_contra fun hn => hne (huniq v ⟨hv, hn⟩)
  have hBl := hB.toIsLetter
  have htS : (O.σ B.t).isSome := by
    rw [O.join]
    rfl
  -- Sharedness propagates along walks of `B` that avoid the survivor.
  have step : ∀ {x y : B.V} (p : B.G.Walk x y), v0 ∉ p.support →
      (O.σ x).isSome → (O.σ y).isSome := by
    intro x y p
    induction p with
    | nil => exact fun _ h => h
    | cons hadj p ih =>
      rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
      rintro ⟨h1, h2⟩ hx
      apply ih h2
      obtain ⟨_, _, _, _, hb, _⟩ := hdis _ hx (Ne.symm h1)
      obtain ⟨_, _, _, _, hb', _⟩ := hb _ hadj
      rw [hb']
      rfl
  by_cases hs : (O.σ B.s).isSome
  swap
  · have v0t : v0 = B.t := by
      by_contra hne
      have v0s : v0 ≠ B.s := fun e => hs (e ▸ hv0.1)
      refine hBl.not_separates v0 ⟨v0s, hne⟩ fun p => ?_
      by_contra hp
      refine hs (step p.reverse (fun h => hp ?_) htS)
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
    left
    intro x hx
    by_contra hne
    obtain ⟨q, hq⟩ := walk_avoid_t hBl.good hBl.conn hne
    refine hs (step q.reverse (fun h => hq ?_) hx)
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, v0t] at h
    exact h
  right
  have v0s : v0 = B.s := (huniq B.s ⟨hs, fun h => h.1 rfl⟩).symm
  have all : ∀ x, (O.σ x).isSome := by
    intro x
    by_cases hx : x = B.s
    · rw [hx]
      exact hs
    obtain ⟨q, hq⟩ := walk_avoid_s hBl.good hBl.conn hx
    refine step q.reverse (fun h => hq ?_) htS
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, v0s] at h
    exact h
  choose f hf using fun x => Option.isSome_iff_exists.mp (all x)
  have finj : Function.Injective f := fun a b h => O.inj a b (f a) (hf a) (h ▸ hf b)
  have ft : f B.t = (seriesList L Ls).s := Option.some.inj ((hf B.t).symm.trans O.join)
  have dis : ∀ v, v ≠ B.s → f v ≠ (seriesList L Ls).t ∧
      (∀ b, B.G.Adj v b → (seriesList L Ls).G.Adj (f v) (f b) ∧ cB s(v, b) = cP s(f v, f b)) ∧
      (∀ w, (seriesList L Ls).G.Adj (f v) w → ∃ b, w = f b ∧ B.G.Adj v b) := by
    intro v hv
    obtain ⟨_, w, hw, hwt, hbB, hbP⟩ := hdis v (all v) (v0s ▸ hv)
    have ew : w = f v := Option.some.inj (hw.symm.trans (hf v))
    subst ew
    refine ⟨hwt, fun b h => ?_, fun w' h => ?_⟩
    · obtain ⟨_, a', b', ha, hb, hadj, hc⟩ := hbB b h
      have ea : a' = f v := Option.some.inj (ha.symm.trans (hf v))
      have eb : b' = f b := Option.some.inj (hb.symm.trans (hf b))
      rw [ea, eb] at hadj hc
      exact ⟨hadj, hc⟩
    · obtain ⟨_, a, b, ha, hb, hadj, _⟩ := hbP w' h
      have ea : a = v := O.inj a v (f v) ha (hf v)
      exact ⟨b, Option.some.inj (hb.symm.trans (hf b)), ea ▸ hadj⟩
  have hom : ∀ a b, B.G.Adj a b →
      (seriesList L Ls).G.Adj (f a) (f b) ∧ cB s(a, b) = cP s(f a, f b) := by
    intro a b hab
    by_cases ha : a = B.s
    · have hb : b ≠ B.s := fun e => hab.ne (ha.trans e.symm)
      have h := (dis b hb).2.1 a hab.symm
      refine ⟨h.1.symm, ?_⟩
      rw [Sym2.eq_swap, h.2, Sym2.eq_swap]
    · exact (dis a ha).2.1 b hab
  obtain ⟨hfe, hef, hu⟩ := cancel_range hBl hL.toIsLetter (fun X hX => (hLs X hX).toIsLetter)
    f finj ft (fun v hv => (dis v hv).1) (fun a b h => (hom a b h).1) (fun v hv => (dis v hv).2.2)
  obtain ⟨einj, es, ehom, erefl, _⟩ :=
    firstEmb_facts L Ls fun X hX => (hLs X hX).toIsLetter.good
  choose φ hφ using hfe
  have φinj : Function.Injective φ := fun a b h => finj (by rw [← hφ a, ← hφ b, h])
  have φsurj : Function.Surjective φ := fun x => by
    obtain ⟨v, hv⟩ := hef x
    exact ⟨v, einj ((hφ v).trans hv)⟩
  have hadj : ∀ a b, L.G.Adj (φ a) (φ b) ↔ B.G.Adj a b := by
    intro a b
    constructor
    · intro h
      have hP := ehom _ _ h
      rw [hφ, hφ] at hP
      have hab : a ≠ b := fun e => h.ne (by rw [e])
      by_cases ha : a = B.s
      · have hb : b ≠ B.s := fun e => hab (ha.trans e.symm)
        obtain ⟨c, hc, hbc⟩ := (dis b hb).2.2 _ hP.symm
        exact (finj hc ▸ hbc).symm
      · obtain ⟨c, hc, hac⟩ := (dis a ha).2.2 _ hP
        exact finj hc ▸ hac
    · intro h
      refine erefl _ _ ?_
      rw [hφ, hφ]
      exact (hom a b h).1
  let Φ : B.G ≃g L.G := ⟨Equiv.ofBijective φ ⟨φinj, φsurj⟩, fun {a b} => hadj a b⟩
  refine ⟨Φ, ?_, ?_, fun a b h => ?_, fun v => ?_⟩
  · change φ B.t = L.s
    exact einj (by rw [hφ, es, ft])
  · change φ B.s = L.t
    exact einj (by rw [hφ, hu])
  · change cB s(a, b) = cP s(firstEmb L Ls (φ a), firstEmb L Ls (φ b))
    rw [hφ, hφ]
    exact (hom a b h).2
  · change O.σ v = some (firstEmb L Ls (φ v))
    rw [hφ]
    exact hf v

/-- **G3b' (concatenation).** In a concatenation exactly one shared vertex (the join) survives. -/
theorem Overlap.concatenation_unique_survivor {C : Type} {B P : TTG} (hB : IsLetterR B)
    (O : Overlap B P) (cB : Coloring C B) (cP : Coloring C P) (h : IsConcatenation O) :
    ∃! v, O.Survives cB cP v := by
  have hBl := hB.toIsLetter
  have htS : (O.σ B.t).isSome := by
    rw [O.join]
    rfl
  refine ⟨B.t, ⟨htS, ?_⟩, fun v hv => h v hv.1⟩
  rintro ⟨_, _, _, _, hb, _⟩
  obtain ⟨b, hadj⟩ := hBl.conn.exists_adj hBl.good.ne.symm
  obtain ⟨_, _, b', _, hb', _⟩ := hb b hadj
  have e : b = B.t := h b (by rw [hb']; rfl)
  exact hadj.ne e.symm

/-- **G3b' (cancellation).** In a cancellation exactly one shared vertex (the one mapped to the end of
the first letter of `P`) survives. -/
theorem Overlap.cancellation_unique_survivor {C : Type} {B L : TTG} {Ls : List TTG}
    (hB : IsLetterR B) (hL : IsLetterR L) (hLs : ∀ X ∈ Ls, IsLetterR X)
    (O : Overlap B (seriesList L Ls)) (cB : Coloring C B) (cP : Coloring C (seriesList L Ls))
    (h : IsCancellation O cB cP) :
    ∃! v, O.Survives cB cP v := by
  -- `hB` and `hL` are not needed: the isomorphism `φ` carries all the structure used.
  have _ := hB
  have _ := hL
  obtain ⟨φ, _, φs, hcol, hσ⟩ := h
  obtain ⟨_, _, ehom, _, enbr⟩ := firstEmb_facts L Ls fun X hX => (hLs X hX).toIsLetter.good
  have hsS : (O.σ B.s).isSome := by
    rw [hσ]
    rfl
  refine ⟨B.s, ⟨hsS, fun h => h.1 rfl⟩, fun v hv => ?_⟩
  by_contra hne
  refine hv.2 ⟨hne, _, hσ v, ?_⟩
  have hφ : φ v ≠ L.t := fun e => hne (φ.injective (e.trans φs.symm))
  refine ⟨(enbr _ hφ).1, fun b hab => ?_, fun w hw => ?_⟩
  · exact ⟨hab, _, _, hσ v, hσ b, ehom _ _ (φ.map_adj_iff.mpr hab), hcol v b hab⟩
  · obtain ⟨y, rfl, hy⟩ := (enbr _ hφ).2 w hw
    have e : φ (φ.symm y) = y := φ.apply_symm_apply y
    have hab : B.G.Adj v (φ.symm y) := φ.map_adj_iff.mp (by rw [e]; exact hy)
    have hσy : O.σ (φ.symm y) = some (firstEmb L Ls y) := by rw [hσ, e]
    have hc := hcol v _ hab
    rw [e] at hc
    exact ⟨hw, v, φ.symm y, hσ v, hσy, hab, hc⟩

end GaussEq

end
