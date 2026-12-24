module

public import GaussEq.Basic

/-!
# The sequential-limit criterion (paper, proof of Corollary 3(b))

"Say the iteration recovers in the sequential limit if for every `ε > 0`,
`limsup_t limsup_n Pr{U_{n,t} > ε} = 0`. ... By part (a), for fixed `t` we have `U_{n,t} → u_t` in
probability. ... Thus the criterion is exactly convergence to zero of the two deterministic variances."
Here `u_t ≥ 0` (it is a maximum of normalized variances).
-/

@[expose] public section

namespace GaussEq

open MeasureTheory Filter Topology

/-- **C3.** If `U_{n,t} → u_t ≥ 0` in probability for each `t`, recovery in the sequential limit holds if
and only if `u_t → 0`. -/
theorem sequential_recovery_iff {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (U : ℕ → ℕ → Ω → ℝ) (u : ℕ → ℝ) (hu : ∀ t, 0 ≤ u t)
    (hconv : ∀ t, TendstoInMeasure P (fun n => U n t) atTop (fun _ => u t)) :
    (∀ ε : ℝ, 0 < ε →
        limsup (fun t => limsup (fun n => P {ω | ε < U n t ω}) atTop) atTop = 0) ↔
      Tendsto u atTop (𝓝 0) := by
  have key : ∀ t ε, 0 < ε → Tendsto (fun n => P {ω | ε ≤ ‖U n t ω - u t‖}) atTop (𝓝 0) :=
    fun t => tendstoInMeasure_iff_norm.mp (hconv t)
  have small : ∀ t ε, u t < ε → limsup (fun n => P {ω | ε < U n t ω}) atTop = 0 := by
    intro t ε htε
    refine Tendsto.limsup_eq ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (key t (ε - u t) (sub_pos.mpr htε)) (fun n => zero_le) fun n => measure_mono fun ω hω => ?_
    have h1 : ε < U n t ω := hω
    change ε - u t ≤ ‖U n t ω - u t‖
    rw [Real.norm_eq_abs]
    exact (by linarith : ε - u t ≤ U n t ω - u t).trans (le_abs_self _)
  have big : ∀ t ε, ε < u t → 1 ≤ limsup (fun n => P {ω | ε < U n t ω}) atTop := by
    intro t ε htε
    have h1 : Tendsto (fun n => 1 - P {ω | u t - ε ≤ ‖U n t ω - u t‖}) atTop (𝓝 (1 - 0)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds (key t (u t - ε) (sub_pos.mpr htε))
        (Or.inl ENNReal.one_ne_top)
    rw [tsub_zero] at h1
    rw [← h1.limsup_eq]
    refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
    have hcover : (Set.univ : Set Ω) ⊆
        {ω | ε < U n t ω} ∪ {ω | u t - ε ≤ ‖U n t ω - u t‖} := by
      intro ω _
      by_cases h : ε < U n t ω
      · exact Or.inl h
      · refine Or.inr ?_
        change u t - ε ≤ ‖U n t ω - u t‖
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact (by linarith [not_lt.mp h] : u t - ε ≤ u t - U n t ω).trans (le_abs_self _)
    have h2 := (measure_mono (μ := P) hcover).trans (measure_union_le _ _)
    rw [measure_univ] at h2
    exact tsub_le_iff_right.mpr h2
  constructor
  · intro H
    rw [Metric.tendsto_nhds]
    intro δ hδ
    by_contra hcon
    have hfreq : ∃ᶠ t in atTop, δ ≤ u t := by
      refine (not_eventually.mp hcon).mono fun t ht => ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu t)] at ht
      exact not_lt.mp ht
    have h1 : (1 : ENNReal) ≤ limsup (fun t => limsup (fun n => P {ω | δ / 2 < U n t ω}) atTop) atTop :=
      le_limsup_of_frequently_le (hfreq.mono fun t ht => big t (δ / 2) (by linarith))
    rw [H (δ / 2) (half_pos hδ)] at h1
    exact absurd h1 (not_le.mpr zero_lt_one)
  · intro H ε hε
    have h1 : (fun t => limsup (fun n => P {ω | ε < U n t ω}) atTop) =ᶠ[atTop] fun _ => 0 :=
      (H.eventually (eventually_lt_nhds hε)).mono fun t ht => small t ε ht
    rw [limsup_congr h1, limsup_const]

end GaussEq

end
