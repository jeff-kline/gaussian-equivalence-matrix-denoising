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
  sorry

end GaussEq

end
