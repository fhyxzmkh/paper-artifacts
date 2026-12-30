import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

set_option autoImplicit false

namespace Paper

local notation "γ" => gaussianReal 0 1

private theorem standardGaussian_charFun (a : ℝ) :
    charFun γ a = Complex.exp (-((a : ℂ) ^ 2) / 2) := by
  rw [charFun_gaussianReal]
  simp [neg_div]

private theorem standardGaussian_pair_linear_fourier (a b : ℝ) :
    (∫ p : ℝ × ℝ, Complex.exp (((a * p.1 + b * p.2 : ℝ) : ℂ) * Complex.I) ∂(Measure.prod γ γ)) =
      Complex.exp (-(((a : ℂ) ^ 2) + ((b : ℂ) ^ 2)) / 2) := by
  simp only [Complex.ofReal_add, Complex.ofReal_mul, add_mul, Complex.exp_add]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp ((a : ℂ) * (x : ℂ) * Complex.I))
    (fun x : ℝ => Complex.exp ((b : ℂ) * (x : ℂ) * Complex.I))]
  have hc (c : ℝ) :
      (∫ x, Complex.exp ((c : ℂ) * (x : ℂ) * Complex.I) ∂γ) = charFun γ c := by
    rw [charFun_apply]
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
  rw [hc, hc, standardGaussian_charFun, standardGaussian_charFun, ← Complex.exp_add]
  congr 1
  ring

theorem standardGaussian_pair_linear_map (c s : ℝ) (h : c^2 + s^2 = 1) :
    (Measure.prod γ γ).map (fun p : ℝ × ℝ => c * p.1 + s * p.2) = γ := by
  let f (p : ℝ × ℝ) := c * p.1 + s * p.2
  have hf : Measurable f := by unfold f; fun_prop
  change (Measure.prod γ γ).map f = γ
  apply Measure.ext_of_charFun
  funext t
  rw [standardGaussian_charFun, charFun_apply, integral_map hf.aemeasurable (by fun_prop)]
  have ht (p : ℝ × ℝ) : inner ℝ (f p) t = (c*t)*p.1 + (s*t)*p.2 := by
    simp only [Real.inner_apply, f]
    ring
  simp only [ht]
  rw [standardGaussian_pair_linear_fourier]
  congr 1
  have hC : (c : ℂ)^2 + (s : ℂ)^2 = 1 := by exact_mod_cast h
  push_cast
  linear_combination (-(t : ℂ)^2 / 2) * hC

theorem standardGaussian_pair_smoothing_reversible (c s : ℝ) (h : c^2 + s^2 = 1) :
    (Measure.prod γ γ).map (fun p : ℝ × ℝ => (p.1, c * p.1 + s * p.2)) =
      (Measure.prod γ γ).map (fun p : ℝ × ℝ => (c * p.1 + s * p.2, p.1)) := by
  let f (p : ℝ × ℝ) := (p.1, c * p.1 + s * p.2)
  let g (p : ℝ × ℝ) := (c * p.1 + s * p.2, p.1)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  change (Measure.prod γ γ).map f = (Measure.prod γ γ).map g
  apply Measure.ext_of_charFunDual
  funext L
  let a := L (1, 0)
  let b := L (0, 1)
  have hL (x y : ℝ) : L (x, y) = a * x + b * y := by
    have hxy : (x, y) = x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    conv_lhs => rw [hxy]
    simp only [map_add, map_smul, smul_eq_mul, a, b, mul_comm]
  have hLf (p : ℝ × ℝ) : L (f p) = (a+c*b)*p.1 + (s*b)*p.2 := by
    dsimp only [f]
    rw [hL]
    ring
  have hLg (p : ℝ × ℝ) : L (g p) = (c*a+b)*p.1 + (s*a)*p.2 := by
    dsimp only [g]
    rw [hL]
    ring
  simp only [charFunDual_apply]
  rw [integral_map hf.aemeasurable (by fun_prop), integral_map hg.aemeasurable (by fun_prop)]
  simp only [hLf, hLg]
  rw [standardGaussian_pair_linear_fourier, standardGaussian_pair_linear_fourier]
  congr 1
  have hC : (c : ℂ)^2 + (s : ℂ)^2 = 1 := by exact_mod_cast h
  push_cast
  linear_combination (((a : ℂ)^2 - (b : ℂ)^2) / 2) * hC

end Paper
