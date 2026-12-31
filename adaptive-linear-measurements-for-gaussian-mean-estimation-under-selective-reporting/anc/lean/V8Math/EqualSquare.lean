import V8Math.EqualDensity

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace EqualGroups

theorem shifted_exponent (y : ℝ) :
    -(y-u)^2/2+(y^2/(2*v)-(y-u)^2/2) = u^2/w + -(y-tiltedMean)^2/(2*(v/w)) := by
  have hv := v_pos
  have hw := w_pos
  unfold tiltedMean
  field_simp
  unfold w
  ring

theorem shifted_factor : (√(2*π))⁻¹*√v = v/√w * (√(2*π*(v/w)))⁻¹ := by
  have h₁ := Real.sqrt_pos_of_pos v_pos
  have h₂ := Real.sqrt_pos_of_pos w_pos
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*π),Real.sqrt_div v_pos.le,mul_inv,inv_div]
  field_simp
  rw [Real.sq_sqrt v_pos.le]

theorem shifted_pdf (y : ℝ) :
    gaussianPDFReal u 1 y * ratio y = multiplier*gaussianPDFReal tiltedMean v₁ y := by
  simp only [gaussianPDFReal_def,ratio,show (v₁:ℝ) = v/w from rfl,NNReal.coe_one,mul_one,
    multiplier]
  rw [mul_mul_mul_comm,← Real.exp_add,shifted_exponent,Real.exp_add,shifted_factor]
  ring

theorem likelihood_square (y : ℝ) :
    gaussianPDFReal 0 v₀ y * likelihood y^2 =
      multiplier*(gaussianPDFReal tiltedMean v₁ y * step y^2) := by
  rw [likelihood,mul_pow,← mul_assoc,sq (ratio y),← mul_assoc,ratio_formula,shifted_pdf,
    mul_assoc]

theorem shifted_distance : tiltedMean-u = √(v/w)*cutoff := by
  have hv := v_pos
  have hw := w_pos
  have hp := Real.sqrt_pos_of_pos hv
  have hq := Real.sqrt_pos_of_pos hw
  rw [tiltedMean,cutoff,Real.sqrt_mul hv.le,Real.sqrt_div hv.le]
  field_simp
  rw [Real.sq_sqrt hw.le]
  unfold w
  ring

theorem shifted_integral : (∫ y, step y^2 ∂gaussianReal tiltedMean v₁) = 1/4+2*Q cutoff := by
  have ht := affine_standard_law tiltedMean (√(v/w)) (v := v₁)
    (Real.sq_sqrt (div_pos v_pos w_pos).le)
  have hp := Real.sqrt_pos_of_pos (div_pos v_pos w_pos)
  rw [← ht.map_eq,integral_map ht.aemeasurable (step_meas.pow_const (2:ℕ)).aestronglyMeasurable]
  have he : (fun x => step (tiltedMean+√(v/w)*x)^2) =ᵐ[standardG]
      (fun x => (1/4:ℝ) + (Iio (-cutoff)).indicator (fun _ => (2:ℝ)) x) := by
    filter_upwards [normal_avoid (-cutoff)] with x hx
    have h : tiltedMean+√(v/w)*x-u = √(v/w)*(x+cutoff) := by linarith [shifted_distance]
    rcases lt_or_gt_of_ne hx with h₁ | h₂
    · have hn := mul_neg_of_pos_of_neg hp (show x+cutoff < 0 by linarith)
      norm_num [step,signWeight,signStep,h,hn,not_lt.mpr hn.le,h₁]
    · have hn := mul_pos hp (show 0 < x+cutoff by linarith)
      norm_num [step,signWeight,signStep,h,hn,not_lt.mpr h₂.le]
  rw [integral_congr_ae he,integral_add (integrable_const _)
    ((integrable_const _).indicator measurableSet_Iio),integral_const,probReal_univ,one_smul,
    integral_indicator_const _ measurableSet_Iio,standardG_lt,neg_neg,smul_eq_mul]
  ring

theorem likelihood_second :
    (∫ y, likelihood y^2 ∂gaussianReal 0 v₀) = 1+chi := by
  have h₀ : v₀ ≠ 0 := (show 0 < v₀ from v_pos).ne'
  have h₁ : v₁ ≠ 0 := (show 0 < v₁ from div_pos v_pos w_pos).ne'
  rw [integral_gaussianReal_eq_integral_smul h₀]
  simp_rw [smul_eq_mul,likelihood_square]
  rw [integral_const_mul]
  have he := shifted_integral
  rw [integral_gaussianReal_eq_integral_smul h₁] at he
  simp only [smul_eq_mul] at he
  rw [he,chi]
  ring

end EqualGroups

end
end V8.RealModel
