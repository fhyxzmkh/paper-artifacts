import V8Math.WitnessMoments

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace ThreePiece

def weight (x : ℝ) := if x < -1.2 then 1.5 else if 2 < x then 0.5 else ratio x
def law := latent.withDensity (fun x => ENNReal.ofReal (weight x))

theorem ratio_meas : Measurable ratio := by unfold ratio logShape;fun_prop

theorem weight_meas : Measurable weight := by
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const ratio_meas)

theorem weight_band (x : ℝ) : weight x ∈ Icc (1-1/2) (1+1/2) := by
  unfold weight
  split_ifs with h k
  · norm_num
  · norm_num
  · obtain ⟨hl,hu⟩ := ratio_band (show x ∈ innerSet from ⟨le_of_not_gt h,le_of_not_gt k⟩)
    exact ⟨by linarith,by linarith⟩

theorem weight_pos (x : ℝ) : 0 < weight x := by linarith [(weight_band x).1]

theorem weight_center {x : ℝ} (hx : x ∈ innerSet) : weight x = ratio x := by
  rw [weight,ite_eq_right (not_lt.mpr hx.1),ite_eq_right (not_lt.mpr hx.2)]

theorem reference_ratio (x : ℝ) :
    gaussianPDFReal 0.3 1 x * ratio x = gaussianPDFReal 0 varianceNN x * factor := by
  simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero,ratio,logShape,
    show (varianceNN:ℝ) = 0.93 from rfl,Real.sqrt_mul (by positivity : 0 ≤ 2*π),witnessSD]
  rw [mul_mul_mul_comm,← Real.exp_add,
    show -(x-0.3)^2/2 + ((x-0.3)^2/2 - x^2/(2*0.93)) = -x^2/(2*0.93) by ring]
  rw [mul_inv]
  ring

theorem ratio_law : latent.withDensity (fun x => ENNReal.ofReal (ratio x)) =
    refLaw.withDensity (fun _ => ENNReal.ofReal factor) := by
  rw [latent,refLaw,gaussianReal_of_var_ne_zero _ one_ne_zero,
    gaussianReal_of_var_ne_zero _ var_pos.ne',
    ← withDensity_mul _ (measurable_gaussianPDF _ _) ratio_meas.ennreal_ofReal,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) measurable_const]
  apply withDensity_congr_ae
  apply ae_of_all
  intro x
  simp only [Pi.mul_apply,gaussianPDF,← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    reference_ratio]

theorem restrict_center : law.restrict innerSet = ENNReal.ofReal factor • refLaw.restrict innerSet := by
  rw [law,restrict_withDensity measurableSet_Icc]
  have h : (fun x => ENNReal.ofReal (weight x)) =ᵐ[latent.restrict innerSet]
      (fun x => ENNReal.ofReal (ratio x)) := by
    filter_upwards [ae_restrict_mem (μ := latent) (show MeasurableSet innerSet from
      measurableSet_Icc)] with x hx
    rw [weight_center hx]
  rw [withDensity_congr_ae h,← restrict_withDensity measurableSet_Icc,ratio_law,
    restrict_withDensity measurableSet_Icc,withDensity_const]

theorem restrict_left : law.restrict leftSet = ENNReal.ofReal 1.5 • latent.restrict leftSet := by
  rw [law,restrict_withDensity measurableSet_Iio,← withDensity_const]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := latent) (show MeasurableSet leftSet from
    measurableSet_Iio)] with x hx
  rw [weight,ite_eq_left (mem_Iio.mp hx)]

theorem restrict_right : law.restrict rightSet = ENNReal.ofReal 0.5 • latent.restrict rightSet := by
  rw [law,restrict_withDensity measurableSet_Ioi,← withDensity_const]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := latent) (show MeasurableSet rightSet from
    measurableSet_Ioi)] with x hx
  rw [weight,ite_eq_right (show ¬ x < -1.2 by linarith [mem_Ioi.mp hx]),ite_eq_left (mem_Ioi.mp hx)]

end ThreePiece

end
end V8.RealModel
