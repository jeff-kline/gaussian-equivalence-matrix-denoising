module

public import GaussEq.Basic

/-!
# Correction algebra (paper, Section 6.4)

In either reference channel the input is `R = x + z`, with signal `x` of power `P` and noise `z` of
variance `t` orthogonal to it. An estimate `F` of raw risk `M` has squared norm and signal overlap
`P - M` and input overlap `P`. The paper sets `a = M / t` and corrects to `(F - a R) / (1 - a)`. This
file proves, in any real inner product space, that `M < t`, that the corrected output has zero noise
overlap, and that its squared error is `t M / (t - M)`.
-/

@[expose] public section

namespace GaussEq

open RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **C1a.** The raw risk is below the noise variance: `P² ≤ (P - M)(P + t)` by Cauchy–Schwarz, hence
`M ≤ P t / (P + t) < t`. -/
theorem risk_lt_variance (x z F : E) (P t M : ℝ) (ht : 0 < t)
    (hxz : ⟪x, z⟫ = 0) (hx : ‖x‖ ^ 2 = P) (hz : ‖z‖ ^ 2 = t)
    (hF : ‖F‖ ^ 2 = P - M) (hFR : ⟪F, x + z⟫ = P) :
    M < t := by
  have hxz' : ‖x + z‖ ^ 2 = P + t := by
    rw [norm_add_sq_real, hxz, hx, hz]; ring
  have hP : 0 ≤ P := hx ▸ sq_nonneg _
  have hcs := real_inner_mul_inner_self_le F (x + z)
  rw [hFR, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hF, hxz'] at hcs
  by_contra h
  rw [not_lt] at h
  nlinarith [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ P + t), mul_pos ht ht]

/-- **C1b.** With `a = M / t`, the corrected output `(1 - a)⁻¹ • (F - a • (x + z))` has zero overlap with
the noise and squared error `t M / (t - M)`. -/
theorem corrected_output (x z F : E) (P t M : ℝ) (ht : 0 < t)
    (hxz : ⟪x, z⟫ = 0) (hx : ‖x‖ ^ 2 = P) (hz : ‖z‖ ^ 2 = t)
    (hF : ‖F‖ ^ 2 = P - M) (hFx : ⟪F, x⟫ = P - M) (hFR : ⟪F, x + z⟫ = P) :
    let a := M / t
    let Fc := (1 - a)⁻¹ • (F - a • (x + z))
    ⟪Fc, z⟫ = 0 ∧ ‖x - Fc‖ ^ 2 = t * M / (t - M) := by
  intro a Fc
  have hMt : M < t := risk_lt_variance x z F P t M ht hxz hx hz hF hFR
  have ha : 1 - a ≠ 0 := by
    have h1 : a < 1 := (div_lt_one ht).mpr hMt
    exact (sub_pos.mpr h1).ne'
  have hFz : ⟪F, z⟫ = M := by
    rw [inner_add_right] at hFR; linarith
  have hxF : ⟪x, F⟫ = P - M := by rw [real_inner_comm]; exact hFx
  have hat : a * t = M := div_mul_cancel₀ M ht.ne'
  have hzz : ⟪z, z⟫ = t := by rw [real_inner_self_eq_norm_sq, hz]
  constructor
  · show ⟪(1 - a)⁻¹ • (F - a • (x + z)), z⟫ = 0
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, inner_add_left, hxz, hzz, hFz,
      zero_add, hat, sub_self, mul_zero]
  · have hdiff : x - Fc = (1 - a)⁻¹ • ((x - F) + a • z) := by
      show x - (1 - a)⁻¹ • (F - a • (x + z)) = _
      rw [eq_inv_smul_iff₀ ha, smul_sub, smul_inv_smul₀ ha]
      module
    rw [hdiff, norm_smul, mul_pow, norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right,
      inner_sub_left, norm_smul a z, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      hx, hz, hF, hxz, hFz, hxF]
    have htM : t - M ≠ 0 := (sub_pos.mpr hMt).ne'
    have ht0 : t ≠ 0 := ht.ne'
    show ((1 - M / t)⁻¹) ^ 2 * (P - 2 * (P - M) + (P - M) + 2 * (M / t * (0 - M)) + (M / t) ^ 2 * t)
      = t * M / (t - M)
    field_simp
    ring

end GaussEq

end
