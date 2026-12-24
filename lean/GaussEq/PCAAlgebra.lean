module

public import GaussEq.Basic

/-!
# Hypothesis algebra for Corollary 3 (paper, Sections 2.4 and 7.3)

For the Gaussian-product model He et al. find `d_L = γ (1 + β - β γ)` and `d_s = ρ` (their (53); not
formalized here). This file checks the facts the paper derives from these formulas: the factorization
`1 - d_L = (1 - γ)(1 - β γ)`, the bounds `0 < d_L < 1`, and that for `0 < γ < 1` the equation
`D = d_L + d_s = 1` holds exactly on the curve `γ = γ_loc(ρ; β)` (He et al.'s (54)).
-/

@[expose] public section

namespace GaussEq

/-- `d_L` for the Gaussian-product model (He et al., (53)). -/
noncomputable def dL (β γ : ℝ) : ℝ := γ * (1 + β - β * γ)

/-- The boundary `γ_loc(ρ; β)` (He et al., (54)). -/
noncomputable def gammaLoc (ρ β : ℝ) : ℝ := (1 + β - Real.sqrt ((1 - β) ^ 2 + 4 * β * ρ)) / (2 * β)

/-- **C2a.** `1 - d_L = (1 - γ)(1 - β γ)`. -/
theorem one_sub_dL (β γ : ℝ) : 1 - dL β γ = (1 - γ) * (1 - β * γ) := by
  unfold dL
  ring

/-- **C2b.** For `0 < β ≤ 1` and `0 < γ < 1`, `0 < d_L < 1`. -/
theorem dL_mem_Ioo {β γ : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hγ : 0 < γ) (hγ1 : γ < 1) :
    0 < dL β γ ∧ dL β γ < 1 := by
  have h : β * γ < 1 := by nlinarith
  refine ⟨mul_pos hγ (by linarith), ?_⟩
  have h2 := mul_pos (sub_pos.mpr hγ1) (sub_pos.mpr h)
  rw [← one_sub_dL] at h2
  linarith

/-- **C2c.** For `0 < β ≤ 1`, `0 ≤ ρ < 1` and `0 < γ < 1`: `d_L + ρ = 1` if and only if
`γ = γ_loc(ρ; β)`. The other root of the quadratic is at least `(1 + β) / (2 β) ≥ 1`. -/
theorem D_eq_one_iff {β ρ γ : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hγ : 0 < γ) (hγ1 : γ < 1) :
    dL β γ + ρ = 1 ↔ γ = gammaLoc ρ β := by
  -- `hρ1` and `hγ` are part of the paper's range but the proof does not need them.
  have _unused := And.intro hρ1 hγ
  have hdisc : 0 ≤ (1 - β) ^ 2 + 4 * β * ρ := by positivity
  have hS := Real.sq_sqrt hdisc
  have hS0 := Real.sqrt_nonneg ((1 - β) ^ 2 + 4 * β * ρ)
  have hneg : 2 * β * γ - (1 + β) < 0 := by nlinarith
  have hβ2 : (2 * β) ≠ 0 := by positivity
  unfold gammaLoc dL
  rw [eq_div_iff hβ2]
  generalize Real.sqrt ((1 - β) ^ 2 + 4 * β * ρ) = S at hS hS0 ⊢
  constructor
  · intro h
    have hsq : (2 * β * γ - (1 + β)) ^ 2 = S ^ 2 := by
      rw [hS]; linear_combination (-4 * β) * h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h' | h'
    · linarith
    · linarith
  · intro h
    have h' : 2 * β * γ - (1 + β) = -S := by linarith
    have hsq : (2 * β * γ - (1 + β)) ^ 2 = (1 - β) ^ 2 + 4 * β * ρ := by
      rw [h', neg_sq, hS]
    have h0 : 4 * β * (γ * (1 + β - β * γ) + ρ - 1) = 0 := by linear_combination (-1) * hsq
    rcases mul_eq_zero.mp h0 with h1 | h1
    · linarith
    · linarith

end GaussEq

end
