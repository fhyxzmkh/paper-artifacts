import V8Math.GradientMoment

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {κ : Type} [Fintype κ] {F : (κ → ℝ) → ℝ} {G : (κ → ℝ) → κ → ℝ}

theorem product_gaussian_cauchy {f g : (κ → ℝ) → ℝ} (hf : MemLp f 2 (gaussianRows κ))
    (hg : MemLp g 2 (gaussianRows κ)) :
    (∫ x, f x*g x ∂gaussianRows κ) ≤
      √(∫ x, f x^2 ∂gaussianRows κ) * √(∫ x, g x^2 ∂gaussianRows κ) := by
  have he : (∫ x, f x*g x ∂gaussianRows κ) = inner ℝ (hg.toLp g) (hf.toLp f) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
    simp only [RCLike.inner_apply,conj_trivial,hx,hy]
  rw [he,realLp_square hf,realLp_square hg,Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _),mul_comm]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

def squareGradient (F : (κ → ℝ) → ℝ) (G : (κ → ℝ) → κ → ℝ) (x : κ → ℝ) :=
  (2*F x) • G x

theorem squareGradient_spec (h : HasRowGradient F G) :
    HasRowGradient (fun x => F x^2) (squareGradient F G) := by
  intro x v t hx
  rw [squareGradient,rowRead_scale]
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_def] using (h x v t hx).pow 2

theorem squareGradient_energy (F : (κ → ℝ) → ℝ) (G : (κ → ℝ) → κ → ℝ) (x : κ → ℝ) :
    rowEnergy (squareGradient F G) x = 4*(F x^2*rowEnergy G x) := by
  simp only [rowEnergy,squareGradient,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  ring

theorem gaussian_odd_fourth (hc : Continuous F) (he : ∀ x, F (-x) = -F x)
    (hf : MemLp (fun x => F x ^ 2) 2 (gaussianRows κ)) (hg : HasRowGradient F G)
    (cg : Continuous G) (hi : MemLp (rowEnergy G) 2 (gaussianRows κ)) :
    (∫ x, F x^4 ∂gaussianRows κ) ≤ (∫ x, F x ^ 2 ∂gaussianRows κ)^2 +
      2*√(∫ x, F x^4 ∂gaussianRows κ)*√(∫ x, rowEnergy G x ^ 2 ∂gaussianRows κ) := by
  have hc' : Continuous (squareGradient F G) := (continuous_const.mul hc).smul cg
  have he' (x) : F (-x)^2 = F x^2 := by rw [he,neg_sq]
  have hi' : Integrable (rowEnergy (squareGradient F G)) (gaussianRows κ) := by
    rw [show rowEnergy (squareGradient F G) = fun x => 4*(F x^2*rowEnergy G x)
      from funext (squareGradient_energy F G)]
    exact (show Integrable (fun x => F x^2*rowEnergy G x) (gaussianRows κ)
      from hf.integrable_mul hi).const_mul 4
  have h := even_gaussian_poincare (F := fun x => F x ^ 2) (hc.pow 2) he' hf
    (squareGradient_spec hg) hc' hi'
  have hh := product_gaussian_cauchy hf hi
  have h4 (x : ℝ) : (x^2)^2 = x^4 := by ring
  simp_rw [h4] at h hh
  simp_rw [squareGradient_energy,integral_const_mul] at h
  linarith only [h,hh]

end
end V8.RealModel
