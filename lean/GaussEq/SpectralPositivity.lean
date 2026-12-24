module

public import GaussEq.Basic

/-!
# Strict positivity of the spectral risk (paper, Section 6.5)

Two ingredients of the argument that the spectral raw risk `M` is positive.

(a) If a spectral estimate `F` satisfies `F Tᵀ = T Fᵀ`, then
`‖B Tᵀ - T Bᵀ‖_F ≤ 2 ‖T‖_op ‖B - F‖_F`. Here `K` is any bound on the operator norm of `T`.

(b) "The conditional mean of its square given `B` is `2τ(m-1)/n · ‖B‖_F²/m`": for a random matrix `Z`
whose raw second moments are `E[Z_ij Z_kl] = v` if `(i,j) = (k,l)` and `0` otherwise (Gaussian entries of variance `τ/n` in the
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
  set D : Matrix (Fin m) (Fin n) ℝ := B - F with hD
  set X : Matrix (Fin m) (Fin m) ℝ := D * Tᵀ with hX
  have hXt : T * Dᵀ = Xᵀ := by rw [hX, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hsplit : B * Tᵀ - T * Bᵀ = X - Xᵀ := by
    rw [← hXt, hX, hD, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, hFT]
    abel
  have hnorm : ∀ Y : Matrix (Fin m) (Fin m) ℝ, Real.sqrt (frobSq Y) =
      ‖(WithLp.toLp 2 (fun p : Fin m × Fin m => Y p.1 p.2) : EuclideanSpace ℝ (Fin m × Fin m))‖ := by
    intro Y
    rw [EuclideanSpace.norm_eq]
    congr 1
    rw [frobSq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have htr : frobSq Xᵀ = frobSq X := by
    unfold frobSq
    rw [Finset.sum_comm]
    rfl
  have htri : Real.sqrt (frobSq (X - Xᵀ)) ≤ Real.sqrt (frobSq X) + Real.sqrt (frobSq Xᵀ) := by
    rw [hnorm, hnorm, hnorm]
    exact norm_sub_le (WithLp.toLp 2 (fun p : Fin m × Fin m => X p.1 p.2) :
      EuclideanSpace ℝ (Fin m × Fin m)) (WithLp.toLp 2 (fun p : Fin m × Fin m => Xᵀ p.1 p.2))
  have hXle : frobSq X ≤ K ^ 2 * frobSq D := by
    unfold frobSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans (le_of_eq ?_) (hK (fun j => D i j))
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hX, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.transpose_apply, mul_comm]
  have hs : Real.sqrt (frobSq X) ≤ K * Real.sqrt (frobSq D) := by
    refine (Real.sqrt_le_sqrt hXle).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK0]
  rw [hsplit]
  rw [htr] at htri
  linarith

/-- **P2b.** The second-moment identity. -/
theorem commutator_second_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (Z : Ω → Matrix (Fin m) (Fin n) ℝ)
    (hZ : ∀ i j, MemLp (fun ω => Z ω i j) 2 P) {v : ℝ}
    (hcov : ∀ i j k l, ∫ ω, Z ω i j * Z ω k l ∂P = if i = k ∧ j = l then v else 0) :
    ∫ ω, frobSq (B * (Z ω)ᵀ - Z ω * Bᵀ) ∂P = 2 * v * ((m : ℝ) - 1) * frobSq B := by
  have hint : ∀ a b c d, Integrable (fun ω => Z ω a b * Z ω c d) P := fun a b c d =>
    (hZ a b).integrable_mul (hZ c d)
  have hterm : ∀ i k j l,
      Integrable (fun ω => (B i j * Z ω k j - Z ω i j * B k j) * (B i l * Z ω k l - Z ω i l * B k l)) P ∧
      ∫ ω, (B i j * Z ω k j - Z ω i j * B k j) * (B i l * Z ω k l - Z ω i l * B k l) ∂P =
        if j = l then v * (B i j ^ 2 + B k j ^ 2 - 2 * (if i = k then B i j * B k j else 0))
        else 0 := by
    intro i k j l
    have e : (fun ω => (B i j * Z ω k j - Z ω i j * B k j) * (B i l * Z ω k l - Z ω i l * B k l)) =
        fun ω => B i j * B i l * (Z ω k j * Z ω k l) - B i j * B k l * (Z ω k j * Z ω i l)
          - B k j * B i l * (Z ω i j * Z ω k l) + B k j * B k l * (Z ω i j * Z ω i l) := by
      funext ω
      ring
    have h1 := (hint k j k l).const_mul (B i j * B i l)
    have h2 := (hint k j i l).const_mul (B i j * B k l)
    have h3 := (hint i j k l).const_mul (B k j * B i l)
    have h4 := (hint i j i l).const_mul (B k j * B k l)
    rw [e]
    refine ⟨((h1.sub' h2).sub' h3).add h4, ?_⟩
    rw [integral_add ((h1.sub' h2).sub' h3) h4, integral_sub (h1.sub' h2) h3, integral_sub h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hcov, hcov, hcov, hcov]
    by_cases hjl : j = l
    · subst hjl
      by_cases hik : i = k
      · subst hik
        rw [ite_eq_left (show i = i ∧ j = j from ⟨rfl, rfl⟩), ite_eq_left (show j = j from rfl),
          ite_eq_left (show i = i from rfl)]
        ring
      · have hki : ¬ k = i := Ne.symm hik
        rw [ite_eq_left (show k = k ∧ j = j from ⟨rfl, rfl⟩),
          ite_eq_right (show ¬(k = i ∧ j = j) from fun h => hki h.1),
          ite_eq_right (show ¬(i = k ∧ j = j) from fun h => hik h.1),
          ite_eq_left (show i = i ∧ j = j from ⟨rfl, rfl⟩), ite_eq_left (show j = j from rfl), ite_eq_right hik]
        ring
    · simp only [hjl, and_false, ite_false]
      ring
  have hsum : (fun ω => frobSq (B * (Z ω)ᵀ - Z ω * Bᵀ)) = fun ω => ∑ i, ∑ k, ∑ j, ∑ l,
      (B i j * Z ω k j - Z ω i j * B k j) * (B i l * Z ω k l - Z ω i l * B k l) := by
    funext ω
    unfold frobSq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
  have hval : ∫ ω, frobSq (B * (Z ω)ᵀ - Z ω * Bᵀ) ∂P = ∑ i, ∑ k, ∑ j,
      v * (B i j ^ 2 + B k j ^ 2 - 2 * (if i = k then B i j * B k j else 0)) := by
    rw [hsum, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (hterm i k j l).1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun l _ => (hterm i k j l).1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (hterm i k j l).1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun l _ => (hterm i k j l).1]
    simp only [(hterm i k j _).2]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  have h1 : ∑ i : Fin m, ∑ _k : Fin m, ∑ j, B i j ^ 2 = (m : ℝ) * frobSq B := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [frobSq, Finset.mul_sum]
  have h2 : ∑ _i : Fin m, ∑ k : Fin m, ∑ j, B k j ^ 2 = (m : ℝ) * frobSq B := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  have h3 : ∑ i, ∑ k, ∑ j, (if i = k then B i j * B k j else 0) = frobSq B := by
    unfold frobSq
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), sq]
  rw [hval]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2, h3]
  ring

end GaussEq

end
