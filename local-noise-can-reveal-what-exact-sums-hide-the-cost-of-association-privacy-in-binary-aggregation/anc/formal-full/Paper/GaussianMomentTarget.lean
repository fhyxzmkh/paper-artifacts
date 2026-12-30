import Paper.HermiteMomentBasis
import Paper.GaussianInteriorSmoothing
import Paper.Targets

set_option autoImplicit false

namespace Paper

open Polynomial MeasureTheory ProbabilityTheory
open scoped Polynomial

private theorem linearMap_eq_of_eq_monomials
    (L₁ L₂ : ℝ[X] →ₗ[ℝ] ℝ) {k : ℕ}
    (h : ∀ j : ℕ, j ≤ k → L₁ (X^j) = L₂ (X^j))
    (p : ℝ[X]) (hp : p.natDegree ≤ k) : L₁ p = L₂ p := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  conv_rhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Polynomial.smul_eq_C_mul,map_smul,map_smul,h j ((le_natDegree_of_mem_supp j hj).trans hp)]

private theorem weightedGaussianPolynomial_integrable (w : ℝ → ℝ) (hw : Measurable w)
    {R : ℝ} (hb : ∀ x, 1 ≤ w x ∧ w x ≤ R) (p : ℝ[X]) :
    Integrable (fun x => p.eval x*w x) standardGaussian := by
  have hp := polynomialEval_integrable_gaussian p 0 1
  apply (hp.norm.const_mul R).mono' (hp.aestronglyMeasurable.mul hw.aestronglyMeasurable)
  exact ae_of_all _ fun x => by
    change ‖p.eval x * w x‖ ≤ R * ‖p.eval x‖
    rw [norm_mul, Real.norm_of_nonneg (zero_le_one.trans (hb x).1), mul_comm R]
    exact mul_le_mul_of_nonneg_left (hb x).2 (norm_nonneg _)

private theorem weightedPolynomialFunctional_one (w : ℝ → ℝ)
    (h : ∀ p : ℝ[X], Integrable (fun x => p.eval x*w x) standardGaussian)
    (h₁ : ∀ x, 1 ≤ w x) :
    weightedPolynomialFunctional w h 1 = 1 := by
  have hi : Integrable w standardGaussian := by
    simpa only [eval_one,one_mul] using h 1
  have hpos : 1 ≤ ∫ x, w x ∂standardGaussian := by
    simpa [standardGaussian] using
      integral_mono (integrable_const (1 : ℝ)) hi h₁
  rw [weightedPolynomialFunctional_apply]
  simp only [eval_one,one_mul]
  exact div_self (zero_lt_one.trans_le hpos).ne'

theorem gaussianMomentFeasible_iff_mem_hermiteMomentCurve {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) (m : ℝ) :
    GaussianMomentFeasible ε k m ↔
      m ∈ momentCurveGains (gaussianMomentBody k (Real.exp ε)) := by
  have hR : 1 ≤ Real.exp ε := Real.one_le_exp_iff.2 hε
  change (0 ≤ m ∧ _) ↔ 0 ≤ m ∧ hermiteMomentCurve k m ∈ gaussianMomentBody k (Real.exp ε)
  rw [mem_gaussianMomentBody_iff hR]
  apply and_congr_right
  intro _
  apply exists_congr
  intro w
  apply and_congr_right
  intro hw
  apply and_congr_right
  intro hb
  let H := weightedGaussianPolynomial_integrable w hw hb
  let L₁ := weightedPolynomialFunctional w H
  let L₂ := gaussianShiftPolynomialFunctional m
  have h₀ : L₁ 1 = L₂ 1 := by
    rw [weightedPolynomialFunctional_one w H (fun x => (hb x).1)]
    simp [L₂,gaussianShiftPolynomialFunctional_apply]
  have hX (j : ℕ) : L₁ (X^j) = L₂ (X^j) ↔
      (∫ z, w z*z^j ∂gaussianReal 0 1)/(∫ z, w z ∂gaussianReal 0 1) =
        ∫ z, z^j ∂gaussianReal m 1 := by
    unfold L₁ L₂
    rw [weightedPolynomialFunctional_apply, gaussianShiftPolynomialFunctional_apply]
    simp only [eval_pow,eval_X, mul_comm _ (w _)]
  have hHerm (j : ℕ) : L₁ (realHermitePolynomial j) = L₂ (realHermitePolynomial j) ↔
      m^j = (∫ x, (realHermitePolynomial j).eval x*w x ∂standardGaussian) /
        (∫ x, w x ∂standardGaussian) := by
    unfold L₁ L₂
    rw [weightedPolynomialFunctional_apply, gaussianShiftPolynomialFunctional_apply]
    have he : (∫ z, (realHermitePolynomial j).eval z ∂gaussianReal m 1) = m^j := by
      simp_rw [← hermiteEval_eq_realHermitePolynomial]
      exact integral_hermiteEval_gaussian_shift j m
    rw [he,eq_comm]
  constructor
  · intro h j
    have hEq (d : ℕ) (hd : d ≤ k) : L₁ (X^d) = L₂ (X^d) := by
      by_cases hd₀ : d = 0
      · simpa only [hd₀,pow_zero] using h₀
      · exact (hX d).2 (h d (by omega) hd)
    exact (hHerm (j.val + 1)).1 (linearMap_eq_of_eq_monomials L₁ L₂ hEq _
      (by rw [realHermitePolynomial_natDegree]; omega))
  · intro h j hj hjk
    have hEq (d : ℕ) (hd : d ≤ k) :
        L₁ (realHermitePolynomial d) = L₂ (realHermitePolynomial d) := by
      by_cases hz : d = 0
      · have he : realHermitePolynomial 0 = 1 := by simp [realHermitePolynomial]
        simpa only [hz,he] using h₀
      · let i : Fin k := ⟨d-1,by omega⟩
        have he : i.val+1 = d := by dsimp [i]; omega
        apply (hHerm d).2
        simpa only [hermiteMomentCurve,he] using h i
    exact (hX j).1 (linearMap_eq_of_eq_hermite L₁ L₂ k hEq (X^j) (by simpa only [natDegree_X_pow] using hjk))

theorem gaussianMomentValue_eq_capacity {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) :
    gaussianMomentValue ε k = gaussianMomentCapacity k (Real.exp ε) := by
  unfold gaussianMomentValue gaussianMomentCapacity
  congr 1
  exact Set.ext (gaussianMomentFeasible_iff_mem_hermiteMomentCurve hε k)

theorem gaussianMomentValue_positive_attained {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 0 < k) :
    0 < gaussianMomentValue ε k ∧ GaussianMomentFeasible ε k (gaussianMomentValue ε k) := by
  rw [gaussianMomentValue_eq_capacity hε.le]
  have h := gaussianMomentCapacity_pos_and_isGreatest hk (Real.one_lt_exp_iff.2 hε)
  exact ⟨h.1,(gaussianMomentFeasible_iff_mem_hermiteMomentCurve hε.le _ _).2 h.2.1⟩

end Paper
