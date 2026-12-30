import Paper.GaussianMomentBody

set_option autoImplicit false

namespace Paper

open MeasureTheory Set Polynomial ProbabilityTheory
open scoped Polynomial

theorem realHermitePolynomial_natDegree (j : ℕ) : (realHermitePolynomial j).natDegree = j := by
  apply le_antisymm (natDegree_map_le.trans (le_of_eq natDegree_hermite))
  apply le_natDegree_of_ne_zero
  change (realHermitePolynomial j).coeff j ≠ 0
  rw [realHermitePolynomial_coeff_degree]
  exact one_ne_zero

/-- Agreement on the first Hermite polynomials gives agreement on every
polynomial of the matching degree. -/
theorem linearMap_eq_of_eq_hermite (L₁ L₂ : ℝ[X] →ₗ[ℝ] ℝ) (k : ℕ)
    (h : ∀ j : ℕ, j ≤ k → L₁ (realHermitePolynomial j) = L₂ (realHermitePolynomial j))
    (p : ℝ[X]) (hp : p.natDegree ≤ k) : L₁ p = L₂ p := by
  induction k generalizing p with
  | zero =>
    have hH : realHermitePolynomial 0 = 1 := by simp [realHermitePolynomial]
    have he : p = p.coeff 0 • realHermitePolynomial 0 := by
      rw [hH,Polynomial.smul_eq_C_mul,mul_one]
      exact Polynomial.eq_C_of_natDegree_le_zero hp
    conv_lhs => rw [he]
    conv_rhs => rw [he]
    rw [map_smul,map_smul,h 0 le_rfl]
  | succ k ih =>
    let a := p.coeff (k+1)
    let q := p-a • realHermitePolynomial (k+1)
    have hq₁ : q.natDegree ≤ k+1 := by
      unfold q
      refine (natDegree_sub_le _ _).trans (max_le hp ?_)
      exact (natDegree_smul_le _ _).trans (le_of_eq (realHermitePolynomial_natDegree _))
    have hq₀ : q.coeff (k+1) = 0 := by
      unfold q
      rw [coeff_sub,Polynomial.smul_eq_C_mul,coeff_C_mul,realHermitePolynomial_coeff_degree,mul_one]
      exact sub_self _
    have hq : q.natDegree ≤ k := by
      by_contra! hn
      have he : q.natDegree = k+1 := le_antisymm hq₁ hn
      have qne : q ≠ 0 := by
        intro hqz
        simp [hqz] at hn
      exact (leadingCoeff_ne_zero.mpr qne) (by rw [leadingCoeff,he,hq₀])
    have hlq := ih (fun j hj => h j (hj.trans (Nat.le_succ _))) q hq
    have hsum : q+a • realHermitePolynomial (k+1) = p := sub_add_cancel _ _
    conv_lhs => rw [← hsum]
    conv_rhs => rw [← hsum]
    rw [map_add,map_add,hlq,map_smul,map_smul,h _ le_rfl]

noncomputable def weightedPolynomialFunctional (w : ℝ → ℝ)
    (h : ∀ p : ℝ[X], Integrable (fun x => p.eval x*w x) standardGaussian) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := (∫ x, p.eval x*w x ∂standardGaussian)/(∫ x, w x ∂standardGaussian)
  map_add' p q := by
    simp only [eval_add,add_mul]
    rw [integral_add (h p) (h q),add_div]
  map_smul' a p := by
    simp only [Polynomial.smul_eq_C_mul,eval_mul,eval_C,mul_assoc,smul_eq_mul]
    rw [integral_const_mul,mul_div_assoc]
    rfl

theorem weightedPolynomialFunctional_apply (w : ℝ → ℝ)
    (h : ∀ p : ℝ[X], Integrable (fun x => p.eval x*w x) standardGaussian) (p : ℝ[X]) :
    weightedPolynomialFunctional w h p =
      (∫ x, p.eval x*w x ∂standardGaussian)/(∫ x, w x ∂standardGaussian) := rfl

noncomputable def gaussianShiftPolynomialFunctional (m : ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x, p.eval x ∂gaussianReal m 1
  map_add' p q := by
    simp only [eval_add]
    exact integral_add (polynomialEval_integrable_gaussian p m 1)
      (polynomialEval_integrable_gaussian q m 1)
  map_smul' a p := by
    simp only [Polynomial.smul_eq_C_mul,eval_mul,eval_C,smul_eq_mul]
    exact integral_const_mul _ _

theorem gaussianShiftPolynomialFunctional_apply (m : ℝ) (p : ℝ[X]) :
    gaussianShiftPolynomialFunctional m p = ∫ x, p.eval x ∂gaussianReal m 1 := rfl

end Paper

