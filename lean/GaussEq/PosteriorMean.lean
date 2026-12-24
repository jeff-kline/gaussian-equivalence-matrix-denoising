module

public import GaussEq.Basic

/-!
# Regularity of the scalar posterior mean (paper, Section 6.4)

"For scalar channel variance `h > 0`, ... `F(y) = E[s | s + √h Z = y]` for standard normal `Z` is
continuous and has at most linear growth for *any* finite-variance prior." The posterior mean is the
ratio of Gaussian-kernel integrals below (the normalizing constant of the kernel cancels). The theorem
assumes only a finite first moment, which is weaker than finite variance.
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
  sorry

end GaussEq

end
