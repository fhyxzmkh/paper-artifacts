import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

set_option autoImplicit false

namespace Paper

open MeasureTheory

noncomputable def standardNormalDensity (x : ℝ) : ℝ :=
  Real.exp (-x^2/2) / Real.sqrt (2*Real.pi)

theorem standardNormalDensity_fourier_inverse (x : ℝ) :
    (∫ s : ℝ, (Real.exp (-s^2/2) : ℂ) * Complex.exp (-(x*s : ℝ)*Complex.I)) =
      (2*(Real.pi : ℂ)) * (standardNormalDensity x : ℂ) := by
  have h := fourierIntegral_gaussian (b := (1:ℂ)/2) (by norm_num [Complex.div_re]) (-(x : ℂ))
  have h₁ (s : ℝ) : (Real.exp (-s^2/2) : ℂ) * Complex.exp (-(x*s : ℝ)*Complex.I) =
      Complex.exp (Complex.I * (-(x : ℂ)) * s) * Complex.exp (-((1:ℂ)/2) * (s : ℂ)^2) := by
    rw [Complex.ofReal_exp, mul_comm]
    congr 2 <;> push_cast <;> ring
  simp_rw [h₁]
  rw [h]
  have hbase : (Real.pi : ℂ)/((1:ℂ)/2) = ((2*Real.pi : ℝ) : ℂ) := by push_cast; ring
  have hexp : -(-(x : ℂ))^2/(4*((1:ℂ)/2)) = ((-x^2/2 : ℝ) : ℂ) := by push_cast; ring
  rw [hbase, hexp, ← Complex.ofReal_exp]
  rw [show (1:ℂ)/2 = ((1/2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity),
    ← Real.sqrt_eq_rpow]
  rw [← Complex.ofReal_mul, standardNormalDensity, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.ofReal_inj]
  have hs : (Real.sqrt (2*Real.pi))^2 = 2*Real.pi := Real.sq_sqrt (by positivity)
  rw [← mul_div_assoc]
  apply (eq_div_iff (show Real.sqrt (2*Real.pi) ≠ 0 by positivity)).2
  rw [show Real.sqrt (2*Real.pi) * Real.exp (-x^2/2) * Real.sqrt (2*Real.pi) =
    (Real.sqrt (2*Real.pi))^2 * Real.exp (-x^2/2) by ring, hs]

end Paper
