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
  sorry

/-- **C1b.** With `a = M / t`, the corrected output `(1 - a)⁻¹ • (F - a • (x + z))` has zero overlap with
the noise and squared error `t M / (t - M)`. -/
theorem corrected_output (x z F : E) (P t M : ℝ) (ht : 0 < t)
    (hxz : ⟪x, z⟫ = 0) (hx : ‖x‖ ^ 2 = P) (hz : ‖z‖ ^ 2 = t)
    (hF : ‖F‖ ^ 2 = P - M) (hFx : ⟪F, x⟫ = P - M) (hFR : ⟪F, x + z⟫ = P) :
    let a := M / t
    let Fc := (1 - a)⁻¹ • (F - a • (x + z))
    ⟪Fc, z⟫ = 0 ∧ ‖x - Fc‖ ^ 2 = t * M / (t - M) := by
  sorry

end GaussEq

end
