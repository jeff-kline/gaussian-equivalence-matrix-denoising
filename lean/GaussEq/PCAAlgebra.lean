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
  sorry

/-- **C2b.** For `0 < β ≤ 1` and `0 < γ < 1`, `0 < d_L < 1`. -/
theorem dL_mem_Ioo {β γ : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hγ : 0 < γ) (hγ1 : γ < 1) :
    0 < dL β γ ∧ dL β γ < 1 := by
  sorry

/-- **C2c.** For `0 < β ≤ 1`, `0 ≤ ρ < 1` and `0 < γ < 1`: `d_L + ρ = 1` if and only if
`γ = γ_loc(ρ; β)`. The other root of the quadratic is at least `(1 + β) / (2 β) ≥ 1`. -/
theorem D_eq_one_iff {β ρ γ : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hγ : 0 < γ) (hγ1 : γ < 1) :
    dL β γ + ρ = 1 ↔ γ = gammaLoc ρ β := by
  sorry

end GaussEq

end
