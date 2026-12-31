import V8Math.WindowPrimitive

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {t : ℝ}

theorem window_poly_id (s : ℝ) (ht : t ∈ Icc (0:ℝ) (1/3)) :
    (lowerCubic (s/(3*(1+t)))-lowerCubic (s/(3*(1-t))))/corrSd t = windowD s t := by
  have hn := corrSd_pos (window_small ht)
  have he := corrSd_sq (window_small ht)
  have ha : 0 < 1+t := by linarith [ht.1]
  have hb : 0 < 1-t := by linarith [ht.2]
  have a : s/(3*(1+t)) = s*(1-t)/(3*corrSd t^2) := by
    field_simp
    rw [he]
    ring
  have b : s/(3*(1-t)) = s*(1+t)/(3*corrSd t^2) := by
    field_simp
    rw [he]
    ring
  rw [a,b]
  unfold lowerCubic windowD windowP' windowY
  field_simp
  linear_combination 2916*s^3*t*he

theorem window_integrand_upper (v : ℝ) (ht : t ∈ Icc (0:ℝ) (1/3)) :
    windowIntegrand v t ≤ windowD (v^2) t := by
  have ha : 0 < 3*(1-t) := by linarith [ht.2]
  have hb : 3*(1-t) ≤ 3*(1+t) := by linarith [ht.1]
  have hh := cubic_exp_diff (div_nonneg (sq_nonneg v) (ha.le.trans hb))
    (div_le_div_of_nonneg_left (sq_nonneg v) ha hb)
  rw [← window_poly_id (v^2) ht,windowIntegrand,neg_div,neg_div]
  exact div_le_div_of_nonneg_right hh (corrSd_pos (window_small ht)).le

theorem windowIntegrand_cont (v : ℝ) :
    ContinuousOn (windowIntegrand v) (Icc 0 (1/3)) := by
  rw [show windowIntegrand v = fun t => corrDensity (v/√3) 1 t - corrDensity (v/√3) (-1) t
    from funext (windowIntegrand_eq v)]
  exact ((corrDensity_cont _ abs_one).sub (corrDensity_cont _ (by norm_num))).mono
    (Icc_subset_Icc_right (by norm_num))

theorem capW_upper (v : ℝ) :
    capW v ≤ 16/π * windowP (v^2) (3/√8) := by
  have hm : uIcc (0:ℝ) (1/3) = Icc 0 (1/3) := uIcc_of_le (by norm_num)
  rw [capW_formula,← windowD_integral]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on (by norm_num) _ _ (fun t => window_integrand_upper v)
  · exact (show ContinuousOn (windowIntegrand v) (uIcc 0 (1/3))
      by rw [hm];exact windowIntegrand_cont v).intervalIntegrable
  · exact (show ContinuousOn (windowD (v^2)) (uIcc 0 (1/3))
      by rw [hm];exact windowD_cont _).intervalIntegrable

end
end V8.RealModel
