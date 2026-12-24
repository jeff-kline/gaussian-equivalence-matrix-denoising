module

public import GaussEq.Basic

/-!
# Regularity of the scalar posterior mean (paper, Section 6.4)

"For scalar channel variance `h > 0`, ... `F(y) = E[s | s + √h Z = y]` for standard normal `Z` is
continuous and has at most linear growth for *any* finite-variance prior." The posterior mean is the
ratio of Gaussian-kernel integrals below (the normalizing constant of the kernel cancels). The theorem
assumes only a finite first moment, which is weaker than finite variance. That this ratio is a version
of the conditional expectation is standard and not formalized here.
-/

@[expose] public section

namespace GaussEq

open MeasureTheory

/-- The posterior mean of `s ~ μ` given `s + √h Z = y`. -/
noncomputable def posteriorMean (μ : Measure ℝ) (h y : ℝ) : ℝ :=
  (∫ s, s * Real.exp (-(y - s) ^ 2 / (2 * h)) ∂μ) / ∫ s, Real.exp (-(y - s) ^ 2 / (2 * h)) ∂μ

/-- **P1.** For a prior with finite first moment and `h > 0`, the posterior mean is continuous and of
at most linear growth. -/
theorem posteriorMean_regular (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    {h : ℝ} (hh : 0 < h) :
    Continuous (posteriorMean μ h) ∧ ∃ K : ℝ, ∀ y, |posteriorMean μ h y| ≤ K * (1 + |y|) := by
  set k : ℝ → ℝ → ℝ := fun y s => Real.exp (-(y - s) ^ 2 / (2 * h)) with hk
  have hkpos : ∀ y s, 0 < k y s := fun y s => Real.exp_pos _
  have hk1 : ∀ y s, k y s ≤ 1 := by
    intro y s
    refine Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
    exact neg_nonpos.mpr (sq_nonneg _)
  have hkc : ∀ y, Continuous (k y) := fun y => by
    simp only [hk]
    fun_prop
  have hkc' : ∀ s, Continuous (fun y => k y s) := fun s => by
    simp only [hk]
    fun_prop
  have hbk : ∀ y s, ‖k y s‖ ≤ 1 := fun y s => by
    rw [Real.norm_eq_abs, abs_of_pos (hkpos y s)]
    exact hk1 y s
  have hbsk : ∀ y s, ‖s * k y s‖ ≤ ‖id s‖ := fun y s => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hbk y s)
  have hIk : ∀ y, Integrable (k y) μ := fun y =>
    Integrable.mono' (integrable_const (1 : ℝ)) (hkc y).aestronglyMeasurable
      (Filter.Eventually.of_forall (hbk y))
  have hIsk : ∀ y, Integrable (fun s => s * k y s) μ := fun y =>
    Integrable.mono' hμ.norm (continuous_id.mul (hkc y)).aestronglyMeasurable
      (Filter.Eventually.of_forall (hbsk y))
  have hD : ∀ y, 0 < ∫ s, k y s ∂μ := fun y => integral_exp_pos (hIk y)
  have hF : posteriorMean μ h = fun y => (∫ s, s * k y s ∂μ) / ∫ s, k y s ∂μ := rfl
  have hcN : Continuous (fun y => ∫ s, s * k y s ∂μ) :=
    continuous_of_dominated (bound := fun s => ‖id s‖)
      (fun y => (continuous_id.mul (hkc y)).aestronglyMeasurable)
      (fun y => Filter.Eventually.of_forall (hbsk y)) hμ.norm
      (Filter.Eventually.of_forall fun s => continuous_const.mul (hkc' s))
  have hcD : Continuous (fun y => ∫ s, k y s ∂μ) :=
    continuous_of_dominated (bound := fun _ => (1 : ℝ))
      (fun y => (hkc y).aestronglyMeasurable)
      (fun y => Filter.Eventually.of_forall (hbk y)) (integrable_const 1)
      (Filter.Eventually.of_forall hkc')
  refine ⟨?_, ?_⟩
  · rw [hF]
    exact hcN.div hcD fun y => (hD y).ne'
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (2 : ENNReal)⁻¹ < μ (Set.Icc (-(n : ℝ)) n) := by
    have hmono : Monotone (fun n : ℕ => Set.Icc (-(n : ℝ)) n) := by
      intro a b hab
      have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
      exact Set.Icc_subset_Icc (neg_le_neg hab') hab'
    have hU : (⋃ n : ℕ, Set.Icc (-(n : ℝ)) n) = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact Set.mem_iUnion.mpr ⟨n, abs_le.mp hn⟩
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hU, measure_univ] at ht
    exact (ht.eventually (eventually_gt_nhds (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two))).exists
  set A : ℝ := (n : ℝ) with hA
  have hA0 : 0 ≤ A := Nat.cast_nonneg n
  have hc : (1 / 2 : ℝ) ≤ μ.real (Set.Icc (-A) A) := by
    have := ENNReal.toReal_mono (measure_ne_top μ _) hn.le
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat] at this
    rw [one_div]
    exact this
  set M : ℝ := ∫ s, ‖id s‖ ∂μ with hM
  have hM0 : 0 ≤ M := integral_nonneg fun s => norm_nonneg _
  refine ⟨2 + A + 2 * M, fun y => ?_⟩
  set e : ℝ := Real.exp (-(|y| + A) ^ 2 / (2 * h)) with he
  have he0 : 0 < e := Real.exp_pos _
  have hmon : ∀ a b : ℝ, b ^ 2 ≤ a ^ 2 →
      Real.exp (-a ^ 2 / (2 * h)) ≤ Real.exp (-b ^ 2 / (2 * h)) := fun a b hab =>
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hab) (by positivity))
  have hyA : 0 ≤ |y| + A := add_nonneg (abs_nonneg y) hA0
  have hDe : e * (1 / 2) ≤ ∫ s, k y s ∂μ := by
    have h1 : ∫ s, (Set.Icc (-A) A).indicator (fun _ => e) s ∂μ ≤ ∫ s, k y s ∂μ := by
      refine integral_mono ((integrable_const e).indicator measurableSet_Icc) (hIk y) fun s => ?_
      by_cases hs : s ∈ Set.Icc (-A) A
      · rw [Set.indicator_of_mem hs]
        refine hmon _ _ (sq_le_sq.mpr ?_)
        rw [abs_of_nonneg hyA]
        exact (abs_sub y s).trans (add_le_add le_rfl (abs_le.mpr hs))
      · rw [Set.indicator_of_notMem hs]
        exact (hkpos y s).le
    rw [integral_indicator_const e measurableSet_Icc, smul_eq_mul, mul_comm] at h1
    exact (mul_le_mul_of_nonneg_left hc he0.le).trans h1
  have hpt : ∀ s, ‖s * k y s‖ ≤ (2 * |y| + A) * k y s + ‖id s‖ * e := by
    intro s
    have hR : 0 ≤ 2 * |y| + A := by positivity
    rw [norm_mul, Real.norm_eq_abs (k y s), abs_of_pos (hkpos y s), id_eq, Real.norm_eq_abs]
    by_cases hs : |s| ≤ 2 * |y| + A
    · exact (mul_le_mul_of_nonneg_right hs (hkpos y s).le).trans
        (le_add_of_nonneg_right (mul_nonneg (abs_nonneg s) he0.le))
    · have h2 : |y| + A ≤ |y - s| := by
        have h3 := abs_sub_abs_le_abs_sub s y
        rw [abs_sub_comm] at h3
        linarith [not_le.mp hs]
      have h4 : k y s ≤ e := by
        refine hmon _ _ (sq_le_sq.mpr ?_)
        rw [abs_of_nonneg hyA]
        exact h2
      exact (mul_le_mul_of_nonneg_left h4 (abs_nonneg s)).trans
        (le_add_of_nonneg_left (mul_nonneg hR (hkpos y s).le))
  have hN : ‖∫ s, s * k y s ∂μ‖ ≤ (2 * |y| + A) * (∫ s, k y s ∂μ) + M * e := by
    have h1 : Integrable (fun s => (2 * |y| + A) * k y s) μ := (hIk y).const_mul _
    have h2 : Integrable (fun s => ‖id s‖ * e) μ := hμ.norm.mul_const e
    have h12 : Integrable (fun s => (2 * |y| + A) * k y s + ‖id s‖ * e) μ := h1.add h2
    refine (norm_integral_le_of_norm_le h12 (Filter.Eventually.of_forall hpt)).trans_eq ?_
    rw [integral_add h1 h2, integral_const_mul, integral_mul_const]
  have hMe : M * e ≤ 2 * M * (∫ s, k y s ∂μ) := by
    have := mul_le_mul_of_nonneg_left hDe (mul_nonneg zero_le_two hM0)
    linarith
  have hfin : ‖∫ s, s * k y s ∂μ‖ ≤ (2 * |y| + A + 2 * M) * (∫ s, k y s ∂μ) := by
    refine hN.trans ?_
    rw [add_mul (2 * |y| + A)]
    exact add_le_add le_rfl hMe
  have hquot : |posteriorMean μ h y| ≤ 2 * |y| + A + 2 * M := by
    rw [hF]
    simp only
    rw [abs_div, abs_of_pos (hD y), div_le_iff₀ (hD y), ← Real.norm_eq_abs]
    exact hfin
  refine hquot.trans ?_
  have h5 : 0 ≤ (A + 2 * M) * |y| := mul_nonneg (by positivity) (abs_nonneg y)
  nlinarith [h5]

end GaussEq

end
