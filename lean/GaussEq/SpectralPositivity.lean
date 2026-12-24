module

public import GaussEq.Basic

/-!
# Strict positivity of the spectral risk (paper, Section 6.5)

Two ingredients of the argument that the spectral raw risk `M` is positive.

(a) If a spectral estimate `F` satisfies `F Tᵀ = T Fᵀ`, then
`‖B Tᵀ - T Bᵀ‖_F ≤ 2 ‖T‖_op ‖B - F‖_F`. Here `K` is any bound on the operator norm of `T`.

(b) "The conditional mean of its square given `B` is `2τ(m-1)/n · ‖B‖_F²/m`": for a random matrix `Z`
whose entries are uncorrelated with common second moment `v` (Gaussian entries of variance `τ/n` in the
paper), `E ‖B Zᵀ - Z Bᵀ‖_F² = 2 v (m - 1) ‖B‖_F²`. Only second moments are used.
-/

@[expose] public section

namespace GaussEq

open MeasureTheory Matrix

/-- The squared Frobenius norm. -/
def frobSq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, X i j ^ 2

/-- **P2a.** The commutator bound. -/
theorem commutator_bound {m n : ℕ} (B F T : Matrix (Fin m) (Fin n) ℝ) (hFT : F * Tᵀ = T * Fᵀ)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x : Fin n → ℝ, ∑ i, (∑ j, T i j * x j) ^ 2 ≤ K ^ 2 * ∑ j, x j ^ 2) :
    Real.sqrt (frobSq (B * Tᵀ - T * Bᵀ)) ≤ 2 * K * Real.sqrt (frobSq (B - F)) := by
  sorry

/-- **P2b.** The second-moment identity. -/
theorem commutator_second_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (Z : Ω → Matrix (Fin m) (Fin n) ℝ)
    (hZ : ∀ i j, MemLp (fun ω => Z ω i j) 2 P) {v : ℝ}
    (hcov : ∀ i j k l, ∫ ω, Z ω i j * Z ω k l ∂P = if i = k ∧ j = l then v else 0) :
    ∫ ω, frobSq (B * (Z ω)ᵀ - Z ω * Bᵀ) ∂P = 2 * v * ((m : ℝ) - 1) * frobSq B := by
  sorry

end GaussEq

end
