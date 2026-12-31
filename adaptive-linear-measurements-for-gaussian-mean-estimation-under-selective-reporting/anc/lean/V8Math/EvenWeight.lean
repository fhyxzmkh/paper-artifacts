import V8Math.PairExpansion
import V8Math.PairJChange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def parityWeight (y x : ℝ) := Real.exp (y^2/2)*Real.cosh (y*x)

variable {f : ℝ → ℝ}

theorem GaussianMoments.translate_lp (hf : GaussianMoments f) (a : ℝ) :
    MemLp (fun x => f (x+a)) 2 standardG := by
  apply (memLp_two_iff_integrable_sq (hf.meas.comp (measurable_id'.add_const a)).aestronglyMeasurable).mpr
  have he : standardG.map (fun x => x+a) = gaussianReal a 1 := by
    rw [standardG,gaussianReal_map_add_const,zero_add]
  have hi : Integrable (fun x => f x^2) (gaussianReal a 1) := by
    rw [gaussian_shift_density,integrable_withDensity_iff (shiftLikelihood_meas _).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have h (x : ℝ) : (ENNReal.ofReal (shiftLikelihood a x)).toReal = shiftLikelihood a x :=
      ENNReal.toReal_ofReal (Real.exp_pos _).le
    simp_rw [h]
    exact (hf.pow 2).lp.integrable_mul (shiftLikelihood_lp a)
  rw [← he,integrable_map_measure (hf.meas.pow_const (2:ℕ)).aestronglyMeasurable
    (measurable_id'.add_const a).aemeasurable] at hi
  exact hi

theorem GaussianMoments.tilt_lp (hf : GaussianMoments f) (a : ℝ) :
    MemLp (tiltTranslate a f) 2 standardG := tiltTranslate_lp a hf.meas (hf.translate_lp a)

theorem parityWeight_eq (y x : ℝ) :
    parityWeight y x = Real.exp (y^2)*evenTilt y x := by
  unfold parityWeight evenTilt shiftLikelihood
  rw [Real.cosh_eq,neg_sq,neg_mul]
  have h1 : Real.exp (y^2/2+y*x) = Real.exp (y^2)*Real.exp (y*x-y^2/2) := by
    rw [← Real.exp_add];congr 1;ring
  have h2 : Real.exp (y^2/2+ -(y*x)) = Real.exp (y^2)*Real.exp (-(y*x)-y^2/2) := by
    rw [← Real.exp_add];congr 1;ring
  rw [Real.exp_add] at h1 h2
  linear_combination h1/2 + h2/2

theorem parityWeight_int (hf : GaussianMoments f) (y : ℝ) :
    Integrable (fun x => parityWeight y x * f x^2) standardG := by
  have hi : Integrable (fun x => evenTilt y x * f x^2) standardG :=
    (evenTilt_lp _).integrable_mul (hf.pow 2).lp
  simp_rw [parityWeight_eq,mul_assoc]
  exact hi.const_mul _

theorem tiltTranslate_odd_square (hf : GaussianMoments f)
    (ho : ∀ x, f (-x) = -f x) (y : ℝ) :
    (∫ x, tiltTranslate y f x^2 ∂standardG) =
      ∫ x, parityWeight y x * f x^2 ∂standardG := by
  have hm : Measurable (fun x => f (x-y)^2) :=
    (hf.meas.comp (measurable_id.sub_const _)).pow_const _
  simp_rw [tiltTranslate_sq,parityWeight_eq,mul_assoc (Real.exp _)]
  rw [integral_const_mul,shiftLikelihood_integral _ hm,integral_const_mul]
  simp_rw [show ∀ x : ℝ, x+2*y-y = x+y from fun x => by ring]
  have he : ∀ x, f (-x)^2 = f x^2 := fun x => by rw [ho,neg_sq]
  rw [shift_mean_components y (hf.pow 2).meas (hf.pow 2).lp,
    gaussian_odd_cross (oddTilt_meas _) (hf.pow 2).meas (oddTilt_odd _) he,add_zero]

theorem small_parityWeight {y x : ℝ} (hy : |y| ≤ 0.03) (hx : |x| ≤ 10) :
    parityWeight y x ≤ 1.047 := by
  have hp : |y*x| ≤ 0.3 := by
    rw [abs_mul]
    exact (mul_le_mul hy hx (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have he : y^2/2+(y*x)^2/2 ≤ 0.04545 := by
    nlinarith only [pow_le_pow_left₀ (abs_nonneg _) hy 2,pow_le_pow_left₀ (abs_nonneg _) hp 2,
      sq_abs y,sq_abs (y*x)]
  apply (mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq (y*x)) (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw [show (0.04545:ℝ) = (4:ℕ)*0.0113625 by norm_num,Real.exp_natCast_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) 4).trans (by norm_num)

end
end V8.RealModel
