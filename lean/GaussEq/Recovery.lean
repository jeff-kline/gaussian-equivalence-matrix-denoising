module

public import GaussEq.Letters

/-!
# Cutting a word at its first join recovers its first letter (paper, Section 3.4)

"Their order is intrinsic, as seen along any simple terminal-to-terminal path. Cutting there recovers the
letters, since the part between successive cuts consists of all edges on those segments."

For a word `series A B` (first letter `A`, rest `B`) with first join `j = inl A.t`:
(i) every walk from `s` to another internal separating vertex passes through `j`, so `j` is the
separating vertex nearest to `s`; and (ii) the edges on simple paths from `s` to `j` are exactly the
edges of the first letter. Applied repeatedly to the rest of the word, this recovers every letter in order
from the graph alone.
-/

@[expose] public section

namespace GaussEq

open SimpleGraph in
/-- A simple path from the first part to the glued vertex uses only edges of the first part. -/
theorem series_path_edges_left {A B : TTG} {x y : (series A B).V}
    (p : (series A B).G.Walk x y) :
    p.IsPath → y = seriesLeftHom A B A.t → ∀ a : A.V, x = seriesLeftHom A B a →
      ∀ e ∈ p.edges, e ∈ Sym2.map (seriesLeftHom A B) '' A.G.edgeSet := by
  induction p with
  | nil =>
    intro _ _ _ _ e he
    simp at he
  | @cons x z y h p ih =>
    intro hp hy a hx e he
    rw [Walk.cons_isPath_iff] at hp
    have hat : a ≠ A.t := by
      intro hat
      apply hp.2
      have hxy : x = y := by rw [hx, hy, hat]
      rw [hxy]
      exact p.end_mem_support
    have key : ∃ c : A.V, z = seriesLeftHom A B c ∧ A.G.Adj a c := by
      rcases (show _ ∨ _ from h) with h' | h'
      · obtain ⟨b, c, hbc, hb, hc⟩ := imageGraph_adj_elim h'
        have hba : b = a := Sum.inl.inj (hb.trans hx)
        exact ⟨c, hc.symm, hba ▸ hbc⟩
      · obtain ⟨b, _, _, hb, _⟩ := imageGraph_adj_elim h'
        exact absurd (seriesRight_eq_inl (a := a) (hb.trans hx)).2 hat
    obtain ⟨c, hz, hac⟩ := key
    rw [Walk.edges_cons] at he
    rcases List.mem_cons.mp he with he | he
    · refine ⟨s(a, c), hac, ?_⟩
      rw [he, hx, hz]
      rfl
    · exact ih hp.1 hy c hz e he

/-- **G2b.** The first join is the internal separator nearest to `s`, and the edges on simple paths from
`s` to it are exactly the edges of the first letter. -/
theorem first_letter_recovered (A B : TTG) (hA : IsLetter A) (hB : IsWord B) :
    (∀ v : (series A B).V, IsInternal (series A B) v → Separates (series A B) v →
        v ≠ Sum.inl A.t → ∀ p : (series A B).G.Walk (series A B).s v, Sum.inl A.t ∈ p.support) ∧
    (∀ e : Sym2 (series A B).V,
        (∃ p : (series A B).G.Walk (series A B).s (Sum.inl A.t), p.IsPath ∧ e ∈ p.edges) ↔
        e ∈ Sym2.map Sum.inl '' A.G.edgeSet) := by
  refine ⟨fun v hv hsep hne p => ?_, fun e => ⟨?_, ?_⟩⟩
  · rcases (series_separating_iff hA.good hB.good hA.not_separates v).mp ⟨hv, hsep⟩ with
      h | ⟨w, ⟨⟨hws, _⟩, _⟩, hw⟩
    · exact absurd h hne
    · refine series_through p ⟨A.s, rfl⟩ fun a h => ?_
      exact hws (seriesRight_eq_inl (a := a) (hw.trans h)).1
  · rintro ⟨p, hp, he⟩
    exact series_path_edges_left p hp rfl A.s rfl e he
  · rintro ⟨e₀, he₀, rfl⟩
    obtain ⟨p, hp, hpe⟩ := hA.good.edges e₀ he₀
    have hL : Function.Injective (seriesLeftHom A B) := fun _ _ h => Sum.inl.inj h
    refine ⟨p.map (seriesLeftHom A B), SimpleGraph.Walk.IsPath.map hL hp, ?_⟩
    erw [SimpleGraph.Walk.edges_map]
    exact List.mem_map.mpr ⟨_, hpe, rfl⟩

end GaussEq

end
