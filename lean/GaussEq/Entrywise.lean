module

public import GaussEq.Restricted
public import GaussEq.Decomposition
public import GaussEq.EntrywiseAux

/-!
# Entrywise product: creation and removal (paper, Section 3.4, "Entrywise product", rule (i))

At a cell, a scalar graph `Q` (a parallel collection of factors) is multiplied by a long scalar factor
`A` (a word of length at least three). Both terminals are shared; an overlap specifies which internal
vertices of `A` coincide with vertices of `Q`. The paper: "equality requires every internal
identification to disappear. ... Connectedness after deleting the terminals forces the whole factor to
pair, and the same reasoning on the opposite internal component shows the pairing covers one whole copy
there. Otherwise no internal vertex is shared. This gives exactly creation and removal."

G4 states this classification; G4' that the removal pattern indeed has every shared internal vertex
disappearing (for creation this is vacuous). Vertex types are omitted, and every eligible shared edge is
paired, as in `GaussEq.Overlap`. G4₀ covers the empty scalar graph (terminals and no edges), where only
the terminals can be shared, so every overlap is a creation.
-/

@[expose] public section

namespace GaussEq

/-- `e` embeds `X` as one of the factors of the parallel collection `parallelList F Fs`. -/
inductive FactorEmb (X : TTG) : (F : TTG) → (Fs : List TTG) → (X.V → (parallelList F Fs).V) → Prop
  | headNil : FactorEmb X X [] (fun v => v)
  | headCons (G : TTG) (Gs : List TTG) : FactorEmb X X (G :: Gs) (fun v => Sum.inl v)
  | tail (F G : TTG) (Gs : List TTG) (e : X.V → (parallelList G Gs).V) :
      FactorEmb X G Gs e → FactorEmb X F (G :: Gs) (fun v => parallelRight F (parallelList G Gs) (e v))

/-- An overlap in the entrywise product of `A` and `Q`: a partial injection sharing both terminals. -/
structure OverlapE (A Q : TTG) where
  σ : A.V → Option Q.V
  inj : ∀ a b w, σ a = some w → σ b = some w → a = b
  map_s : σ A.s = some Q.s
  map_t : σ A.t = some Q.t

namespace OverlapE

variable {C : Type} {A Q : TTG} (O : OverlapE A Q) (cA : Coloring C A) (cQ : Coloring C Q)

/-- The edge `ab` of `A` pairs with an edge of `Q` of the same color. -/
def PairedA (a b : A.V) : Prop :=
  A.G.Adj a b ∧ ∃ a' b', O.σ a = some a' ∧ O.σ b = some b' ∧ Q.G.Adj a' b' ∧ cA s(a, b) = cQ s(a', b')

/-- The edge `a'b'` of `Q` pairs with an edge of `A` of the same color. -/
def PairedQ (a' b' : Q.V) : Prop :=
  Q.G.Adj a' b' ∧ ∃ a b, O.σ a = some a' ∧ O.σ b = some b' ∧ A.G.Adj a b ∧ cA s(a, b) = cQ s(a', b')

/-- An internal vertex `v` of `A` disappears: it is shared and every edge at `v` in `A` and at its image
in `Q` has paired. -/
def Disappears (v : A.V) : Prop :=
  IsInternal A v ∧ ∃ w, O.σ v = some w ∧
    (∀ b, A.G.Adj v b → O.PairedA cA cQ v b) ∧ (∀ w', Q.G.Adj w w' → O.PairedQ cA cQ w w')

/-- The removal pattern: `σ` maps `A` by a terminal-preserving, color-preserving isomorphism onto one
factor `X` of `Q`. -/
def IsRemoval {F : TTG} {Fs : List TTG} (O : OverlapE A (parallelList F Fs))
    (cA : Coloring C A) (cQ : Coloring C (parallelList F Fs)) : Prop :=
  ∃ (X : TTG) (e : X.V → (parallelList F Fs).V), FactorEmb X F Fs e ∧
    ∃ φ : TTG.Iso A X, (∀ a b, A.G.Adj a b → cA s(a, b) = cQ s(e (φ.φ a), e (φ.φ b))) ∧
      ∀ v, O.σ v = some (e (φ.φ v))

end OverlapE

/-- The properties of a factor embedding used below. -/
structure EmbProps (X P : TTG) (e : X.V → P.V) : Prop where
  s : e X.s = P.s
  t : e X.t = P.t
  inj : Function.Injective e
  adj : ∀ x y, X.G.Adj x y → P.G.Adj (e x) (e y)
  nbr : ∀ x, IsInternal X x → ∀ w, P.G.Adj (e x) w → ∃ y, e y = w ∧ X.G.Adj x y

theorem EmbProps.internal {X P : TTG} {e : X.V → P.V} (h : EmbProps X P e) {x : X.V}
    (hx : IsInternal X x) : IsInternal P (e x) :=
  ⟨fun c => hx.1 (h.inj (c.trans h.s.symm)), fun c => hx.2 (h.inj (c.trans h.t.symm))⟩

theorem FactorEmb.props {X F : TTG} {Fs : List TTG} {e : X.V → (parallelList F Fs).V}
    (h : FactorEmb X F Fs e) (hF : Good F) (hFs : ∀ Y ∈ Fs, Good Y) :
    EmbProps X (parallelList F Fs) e := by
  induction h with
  | headNil =>
    exact ⟨rfl, rfl, fun _ _ h => h, fun _ _ h => h, fun _ _ w h => ⟨w, rfl, h⟩⟩
  | headCons G Gs =>
    have hP : Good (parallelList G Gs) := good_parallelList Gs G (hFs G List.mem_cons_self)
      fun Y hY => hFs Y (List.mem_cons_of_mem _ hY)
    refine ⟨rfl, rfl, fun _ _ h => Sum.inl.inj h,
      fun _ _ h => (parallelLeftHom X (parallelList G Gs)).map_adj h, fun x hx w h => ?_⟩
    rcases (show _ ∨ _ from h) with h | h
    · obtain ⟨a, b, hab, ha, hb⟩ := imageGraph_adj_elim h
      have ea : a = x := Sum.inl.inj ha
      exact ⟨b, hb, ea ▸ hab⟩
    · obtain ⟨a, _, _, ha, _⟩ := imageGraph_adj_elim h
      rcases parallelRight_eq_inl (a := x) ha with ⟨_, c⟩ | ⟨_, c⟩
      · exact absurd c hx.1
      · exact absurd c hx.2
  | tail F G Gs e _ ih =>
    have hP : Good (parallelList G Gs) := good_parallelList Gs G (hFs G List.mem_cons_self)
      fun Y hY => hFs Y (List.mem_cons_of_mem _ hY)
    have ih := ih (hFs G List.mem_cons_self) fun Y hY => hFs Y (List.mem_cons_of_mem _ hY)
    have hinj := parallelRight_injective F (parallelList G Gs) hF.ne
    refine ⟨?_, ?_, hinj.comp ih.inj,
      fun x y h => (parallelRightHom F (parallelList G Gs) hF.ne).map_adj (ih.adj x y h),
      fun x hx w h => ?_⟩
    · exact (congrArg (parallelRight F (parallelList G Gs)) ih.s).trans (parallelRight_s _ _)
    · exact (congrArg (parallelRight F (parallelList G Gs)) ih.t).trans (parallelRight_t _ _ hP.ne)
    have hex := ih.internal hx
    rcases (show _ ∨ _ from h) with h | h
    · obtain ⟨a, _, _, ha, _⟩ := imageGraph_adj_elim h
      rcases parallelRight_eq_inl (a := a) ha.symm with ⟨c, _⟩ | ⟨c, _⟩
      · exact absurd c hex.1
      · exact absurd c hex.2
    · obtain ⟨a, b, hab, ha, hb⟩ := imageGraph_adj_elim h
      have ea : a = e x := hinj ha
      obtain ⟨y, hy, hxy⟩ := ih.nbr x hx b (ea ▸ hab)
      exact ⟨y, (congrArg (parallelRight F (parallelList G Gs)) hy).trans hb, hxy⟩

/-- Every internal vertex of a parallel collection is an internal vertex of one of its factors. -/
theorem factorEmb_cover :
    ∀ (Fs : List TTG) (F : TTG) (w : (parallelList F Fs).V), IsInternal (parallelList F Fs) w →
      ∃ (X : TTG) (e : X.V → (parallelList F Fs).V) (x : X.V),
        FactorEmb X F Fs e ∧ X ∈ F :: Fs ∧ IsInternal X x ∧ e x = w
  | [], F, w, hw => ⟨F, fun v => v, w, FactorEmb.headNil, List.mem_cons_self, hw, rfl⟩
  | G :: rest, F, w, hw => by
    rcases w with a | ⟨v, hv⟩
    · refine ⟨F, fun v => Sum.inl v, a, FactorEmb.headCons G rest, List.mem_cons_self, ?_, rfl⟩
      exact ⟨fun c => hw.1 (by rw [c]; rfl), fun c => hw.2 (by rw [c]; rfl)⟩
    · obtain ⟨X, e, x, he, hX, hx, hxv⟩ := factorEmb_cover rest G v hv
      refine ⟨X, fun u => parallelRight F (parallelList G rest) (e u), x,
        FactorEmb.tail F G rest e he, List.mem_cons_of_mem _ hX, hx, ?_⟩
      exact (congrArg (parallelRight F (parallelList G rest)) hxv).trans
        ((dite_eq_right hv.1).trans (dite_eq_right hv.2))

/-- The empty scalar graph: two distinct terminals and no edges. -/
def emptyScalar : TTG where
  V := Bool
  G := ⊥
  s := false
  t := true

/-- **G4₀.** In an entrywise product with the empty scalar graph no internal vertex of `A` is shared
(creation). -/
theorem OverlapE.empty_creation {A : TTG} (O : OverlapE A emptyScalar) :
    ∀ v, IsInternal A v → O.σ v = none := by
  intro v hv
  cases h : O.σ v with
  | none => rfl
  | some w =>
    exfalso
    cases w
    · exact hv.1 (O.inj v A.s false h O.map_s)
    · exact hv.2 (O.inj v A.t true h O.map_t)

/-- **G4.** If every shared internal vertex of the long factor `A` disappears, then either no internal
vertex of `A` is shared (creation) or the overlap is a removal of one whole factor isomorphic to `A`.
The length of `A` need not be odd, and the paper's restriction to at most one single-edge factor of `Q`
is not needed. -/
theorem OverlapE.creation_or_removal {C : Type} {A F : TTG} {Fs : List TTG} {n : ℕ}
    (hA : IsWordR A n) (hn : 3 ≤ n) (hF : IsFactorR F) (hFs : ∀ X ∈ Fs, IsFactorR X)
    (O : OverlapE A (parallelList F Fs)) (cA : Coloring C A) (cQ : Coloring C (parallelList F Fs))
    (h : ∀ v, IsInternal A v → (O.σ v).isSome → O.Disappears cA cQ v) :
    (∀ v, IsInternal A v → O.σ v = none) ∨ O.IsRemoval cA cQ := by
  by_cases hnone : ∀ v, IsInternal A v → O.σ v = none
  · exact Or.inl hnone
  refine Or.inr ?_
  have hex : ∃ v w, IsInternal A v ∧ O.σ v = some w := by
    by_contra hc
    refine hnone fun v hv => ?_
    cases hσ : O.σ v with
    | none => rfl
    | some w => exact absurd ⟨v, w, hv, hσ⟩ hc
  obtain ⟨v₀, w₀, hv₀, hσ₀⟩ := hex
  have hfac : ∀ Y ∈ F :: Fs, IsFactorR Y := by
    intro Y hY
    rcases List.mem_cons.mp hY with h | h
    · exact h ▸ hF
    · exact hFs Y h
  -- The image of an internal vertex of `A` is internal in `Q`, and conversely.
  have hint : ∀ a w, IsInternal A a → O.σ a = some w → IsInternal (parallelList F Fs) w := by
    intro a w ha hσ
    exact ⟨fun c => ha.1 (O.inj a A.s _ hσ (c ▸ O.map_s)),
      fun c => ha.2 (O.inj a A.t _ hσ (c ▸ O.map_t))⟩
  have hint' : ∀ a w, O.σ a = some w → IsInternal (parallelList F Fs) w → IsInternal A a := by
    intro a w hσ hw
    constructor
    · intro c
      rw [c, O.map_s] at hσ
      exact hw.1 (Option.some.inj hσ).symm
    · intro c
      rw [c, O.map_t] at hσ
      exact hw.2 (Option.some.inj hσ).symm
  obtain ⟨X, e, x₀, he, hX, hx₀, hxw⟩ := factorEmb_cover Fs F w₀ (hint v₀ w₀ hv₀ hσ₀)
  have hp := he.props hF.good fun Y hY => (hFs Y hY).good
  have hXlong := (hfac X hX).long x₀ hx₀
  have hAlong := hA.long (Nat.le_trans (by decide) hn)
  have hdis : ∀ a x, IsInternal A a → O.σ a = some (e x) → O.Disappears cA cQ a := by
    intro a x ha hσ
    exact h a ha (by rw [hσ]; rfl)
  -- Every internal vertex of `A` maps to an internal vertex of the factor `X`.
  have step : ∀ a b, A.G.Adj a b → IsInternal A a → IsInternal A b →
      (∃ x, IsInternal X x ∧ O.σ a = some (e x)) → ∃ y, IsInternal X y ∧ O.σ b = some (e y) := by
    rintro a b hab ha hb ⟨x, hx, hσ⟩
    obtain ⟨_, w, hw, hAe, _⟩ := hdis a x ha hσ
    obtain ⟨_, a', b', ha', hb', hQ, _⟩ := hAe b hab
    have ea : a' = e x := Option.some.inj (ha'.symm.trans hσ)
    obtain ⟨y, hy, _⟩ := hp.nbr x hx b' (ea ▸ hQ)
    rw [← hy] at hb'
    have hi := hint b _ hb hb'
    exact ⟨y, ⟨fun c => hi.1 (c ▸ hp.s), fun c => hi.2 (c ▸ hp.t)⟩, hb'⟩
  have hinA : ∀ a, IsInternal A a → ∃ x, IsInternal X x ∧ O.σ a = some (e x) := fun a ha =>
    hAlong.1 (fun a => ∃ x, IsInternal X x ∧ O.σ a = some (e x))
      (fun a b hab ha hb => ⟨step a b hab ha hb, step b a hab.symm hb ha⟩)
      v₀ a hv₀ ha ⟨x₀, hx₀, by rw [hxw]; exact hσ₀⟩
  -- The images cover the interior of `X`.
  have step' : ∀ x y, X.G.Adj x y → IsInternal X x → IsInternal X y →
      (∃ a, IsInternal A a ∧ O.σ a = some (e x)) → ∃ b, IsInternal A b ∧ O.σ b = some (e y) := by
    rintro x y hxy hx hy ⟨a, ha, hσ⟩
    obtain ⟨_, w, hw, _, hQe⟩ := hdis a x ha hσ
    have ew : w = e x := Option.some.inj (hw.symm.trans hσ)
    obtain ⟨_, _, b, _, hb, _, _⟩ := hQe (e y) (ew.symm ▸ hp.adj x y hxy)
    exact ⟨b, hint' b _ hb (hp.internal hy), hb⟩
  have hinX : ∀ x, IsInternal X x → ∃ a, IsInternal A a ∧ O.σ a = some (e x) := fun x hx =>
    hXlong.1 (fun x => ∃ a, IsInternal A a ∧ O.σ a = some (e x))
      (fun x y hxy hx hy => ⟨step' x y hxy hx hy, step' y x hxy.symm hy hx⟩)
      x₀ x hx₀ hx ⟨v₀, hv₀, by rw [hxw]; exact hσ₀⟩
  have hsX : O.σ A.s = some (e X.s) := by rw [hp.s]; exact O.map_s
  have htX : O.σ A.t = some (e X.t) := by rw [hp.t]; exact O.map_t
  have htot : ∀ a, ∃ x, O.σ a = some (e x) := by
    intro a
    by_cases has : a = A.s
    · exact ⟨X.s, has ▸ hsX⟩
    by_cases hat : a = A.t
    · exact ⟨X.t, hat ▸ htX⟩
    obtain ⟨x, _, hx⟩ := hinA a ⟨has, hat⟩
    exact ⟨x, hx⟩
  choose f hf using htot
  have finj : Function.Injective f := fun a b c => O.inj a b _ (hf a) (c ▸ hf b)
  have funiq : ∀ a x, O.σ a = some (e x) → f a = x := fun a x c =>
    hp.inj (Option.some.inj ((hf a).symm.trans c))
  have fs : f A.s = X.s := funiq _ _ hsX
  have ft : f A.t = X.t := funiq _ _ htX
  have fsurj : Function.Surjective f := by
    intro x
    by_cases hxs : x = X.s
    · exact ⟨A.s, fs.trans hxs.symm⟩
    by_cases hxt : x = X.t
    · exact ⟨A.t, ft.trans hxt.symm⟩
    obtain ⟨a, _, ha⟩ := hinX x ⟨hxs, hxt⟩
    exact ⟨a, funiq a x ha⟩
  have fint : ∀ a, IsInternal A a → IsInternal X (f a) := fun a ha =>
    ⟨fun c => ha.1 (finj (c.trans fs.symm)), fun c => ha.2 (finj (c.trans ft.symm))⟩
  have fint' : ∀ a, IsInternal X (f a) → IsInternal A a := fun a ha =>
    ⟨fun c => ha.1 (c.symm ▸ fs), fun c => ha.2 (c.symm ▸ ft)⟩
  -- Edges at an internal vertex of `A` map to edges of `X` of the same color.
  have fwd : ∀ a b, IsInternal A a → A.G.Adj a b →
      X.G.Adj (f a) (f b) ∧ cA s(a, b) = cQ s(e (f a), e (f b)) := by
    intro a b ha hab
    obtain ⟨_, w, hw, hAe, _⟩ := hdis a (f a) ha (hf a)
    obtain ⟨_, a', b', ha', hb', hQ, hc⟩ := hAe b hab
    have ea : a' = e (f a) := Option.some.inj (ha'.symm.trans (hf a))
    have eb : b' = e (f b) := Option.some.inj (hb'.symm.trans (hf b))
    subst ea eb
    obtain ⟨y, hy, hxy⟩ := hp.nbr _ (fint a ha) _ hQ
    exact ⟨hp.inj hy ▸ hxy, hc⟩
  have fwd' : ∀ a b, A.G.Adj a b → X.G.Adj (f a) (f b) ∧ cA s(a, b) = cQ s(e (f a), e (f b)) := by
    intro a b hab
    by_cases ha : IsInternal A a
    · exact fwd a b ha hab
    by_cases hb : IsInternal A b
    · obtain ⟨h1, h2⟩ := fwd b a hb hab.symm
      refine ⟨h1.symm, ?_⟩
      rw [Sym2.eq_swap, h2, Sym2.eq_swap]
    have term : ∀ c, ¬ IsInternal A c → c = A.s ∨ c = A.t := by
      intro c hc
      by_cases hcs : c = A.s
      · exact Or.inl hcs
      by_cases hct : c = A.t
      · exact Or.inr hct
      exact absurd ⟨hcs, hct⟩ hc
    rcases term a ha with ea | ea <;> rcases term b hb with eb | eb <;> rw [ea, eb] at hab
    · exact (hab.ne rfl).elim
    · exact (hAlong.2 hab).elim
    · exact (hAlong.2 hab.symm).elim
    · exact (hab.ne rfl).elim
  have bwd : ∀ a b, IsInternal X (f a) → X.G.Adj (f a) (f b) → A.G.Adj a b := by
    intro a b ha hab
    obtain ⟨_, w, hw, _, hQe⟩ := hdis a (f a) (fint' a ha) (hf a)
    have ew : w = e (f a) := Option.some.inj (hw.symm.trans (hf a))
    subst ew
    obtain ⟨_, a₁, b₁, ha₁, hb₁, hA₁, _⟩ := hQe (e (f b)) (hp.adj _ _ hab)
    have e1 : a₁ = a := O.inj a₁ a _ ha₁ (hf a)
    have e2 : b₁ = b := O.inj b₁ b _ hb₁ (hf b)
    rw [e1, e2] at hA₁
    exact hA₁
  have bwd' : ∀ a b, X.G.Adj (f a) (f b) → A.G.Adj a b := by
    intro a b hab
    by_cases ha : IsInternal X (f a)
    · exact bwd a b ha hab
    by_cases hb : IsInternal X (f b)
    · exact (bwd b a hb hab.symm).symm
    have term : ∀ x, ¬ IsInternal X x → x = X.s ∨ x = X.t := by
      intro x hx
      by_cases hxs : x = X.s
      · exact Or.inl hxs
      by_cases hxt : x = X.t
      · exact Or.inr hxt
      exact absurd ⟨hxs, hxt⟩ hx
    rcases term _ ha with ea | ea <;> rcases term _ hb with eb | eb <;> rw [ea, eb] at hab
    · exact (hab.ne rfl).elim
    · exact (hXlong.2 hab).elim
    · exact (hXlong.2 hab.symm).elim
    · exact (hab.ne rfl).elim
  let E : A.V ≃ X.V := Equiv.ofBijective f ⟨finj, fsurj⟩
  let ψ : A.G ≃g X.G := ⟨E, fun {a b} => ⟨bwd' a b, fun hab => (fwd' a b hab).1⟩⟩
  exact ⟨X, e, he, ⟨ψ, fs, ft⟩, fun a b hab => (fwd' a b hab).2, hf⟩

/-- **G4'.** In a removal every internal vertex of `A` is shared and disappears (for any `A`). -/
theorem OverlapE.removal_disappears {C : Type} {A F : TTG} {Fs : List TTG}
    (hF : IsFactorR F) (hFs : ∀ X ∈ Fs, IsFactorR X)
    (O : OverlapE A (parallelList F Fs)) (cA : Coloring C A) (cQ : Coloring C (parallelList F Fs))
    (h : O.IsRemoval cA cQ) :
    ∀ v, IsInternal A v → O.Disappears cA cQ v := by
  obtain ⟨X, e, he, φ, hc, hσ⟩ := h
  have hp := he.props hF.good fun Y hY => (hFs Y hY).good
  intro v hv
  have hx : IsInternal X (φ.φ v) :=
    ⟨fun c => hv.1 (φ.φ.injective (c.trans φ.map_s.symm)),
      fun c => hv.2 (φ.φ.injective (c.trans φ.map_t.symm))⟩
  refine ⟨hv, e (φ.φ v), hσ v, fun b hab => ?_, fun w' hw => ?_⟩
  · exact ⟨hab, _, _, hσ v, hσ b, hp.adj _ _ (φ.φ.map_adj_iff.mpr hab), hc v b hab⟩
  · obtain ⟨y, hy, hxy⟩ := hp.nbr _ hx w' hw
    obtain ⟨b, hb⟩ : ∃ b, φ.φ b = y := ⟨φ.φ.symm y, φ.φ.apply_symm_apply y⟩
    rw [← hb] at hy hxy
    have hab : A.G.Adj v b := φ.φ.map_adj_iff.mp hxy
    rw [← hy] at hw ⊢
    exact ⟨hw, v, b, hσ v, hσ b, hab, hc v b hab⟩

end GaussEq

end
