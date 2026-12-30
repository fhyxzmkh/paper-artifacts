import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

open MeasureTheory intervalIntegral

namespace Paper

/-- Orthogonality of integer frequencies on the symmetric inversion interval. -/
theorem integral_integer_phase (d : ℤ) :
    (∫ s : ℝ in -Real.pi..Real.pi, Complex.exp ((s : ℂ) * ((d : ℂ) * Complex.I))) =
      if d = 0 then (2 * (Real.pi : ℂ)) else 0 := by
  by_cases hd : d = 0
  · subst d
    norm_num [intervalIntegral.integral_const, sub_neg_eq_add, two_mul]
  · rw [ite_eq_right hd]
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    simp_rw [mul_comm (_ : ℂ) ((d : ℂ) * Complex.I)]
    rw [integral_exp_mul_complex (mul_ne_zero hd' Complex.I_ne_zero)]
    have he : Complex.exp ((Real.pi : ℂ) * ((d : ℂ) * Complex.I)) =
        Complex.exp ((-Real.pi : ℝ) * ((d : ℂ) * Complex.I)) := by
      have h := Complex.exp_int_mul_two_pi_mul_I d
      have hh : ((d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) +
          ((-Real.pi : ℝ) * ((d : ℂ) * Complex.I)) =
          (Real.pi : ℂ) * ((d : ℂ) * Complex.I) := by push_cast; ring
      rw [← hh, Complex.exp_add, h, one_mul]
    have hb : Complex.exp (((d : ℂ) * Complex.I) * (Real.pi : ℂ)) =
        Complex.exp (((d : ℂ) * Complex.I) * (-Real.pi : ℝ)) := by
      simpa only [mul_comm ((d : ℂ) * Complex.I)] using he
    rw [hb, sub_self, zero_div]

theorem finite_lattice_mass_fourier_inversion {α : Type*} [Fintype α]
    (m : α → ℝ) (x : α → ℤ) (k : ℤ) :
    (∫ s : ℝ in -Real.pi..Real.pi,
      ∑ a, (m a : ℂ) * Complex.exp ((s : ℂ) * (((x a - k : ℤ) : ℂ) * Complex.I))) =
      2 * (Real.pi : ℂ) * (∑ a, if x a = k then (m a : ℂ) else 0 : ℂ) := by
  classical
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_integer_phase, sub_eq_zero, mul_ite, mul_zero]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => by by_cases h : x a = k <;> simp [h, mul_comm])
  · intro a _
    exact (continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _

end Paper
