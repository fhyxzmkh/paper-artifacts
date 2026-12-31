import V8Math.MillFlux

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {t d : ℝ}

theorem mill_signed_reflect (ht : |t| ≤ 0.012) (d : ℝ) :
    millSignal (-t) d = (millSignal t d).map (fun x => -x) := by
  rcases le_total 0 t with h|h
  · exact millSignal_neg t d ⟨h,by linarith [le_abs_self t]⟩
  have hr := millSignal_neg (-t) d ⟨by linarith,by linarith [neg_le_abs t]⟩
  rw [neg_neg] at hr
  rw [hr,Measure.map_map measurable_neg measurable_neg]
  simp

theorem mill_signed_mean (ht : |t| ≤ 0.012) (d : ℝ) :
    (∫ x, x ∂millSignal t d) = 0 := by
  rcases le_total 0 t with h|h
  · exact millSignal_mean ⟨h,by linarith [le_abs_self t]⟩ d
  have hr := mill_signed_reflect (show |(-t)| ≤ 0.012 by rwa [abs_neg]) d
  rw [neg_neg] at hr
  rw [hr]
  exact reflect_center (millSignal_mean ⟨by linarith,by linarith [neg_le_abs t]⟩ d)

theorem mill_signed_second (ht : |t| ≤ 0.012) (d : ℝ) :
    (∫ x, x^2 ∂millSignal t d) = 1-(t*millBeta d)^2 := by
  rcases le_total 0 t with h|h
  · exact millSignal_second ⟨h,by linarith [le_abs_self t]⟩ d
  have hr := mill_signed_reflect (show |(-t)| ≤ 0.012 by rwa [abs_neg]) d
  rw [neg_neg] at hr
  rw [hr,integral_map (show Measurable (fun x : ℝ => -x) from measurable_neg).aemeasurable
    (f := fun x => x^2) (by fun_prop)]
  simp_rw [neg_sq,millSignal_second (show -t ∈ Icc (0:ℝ) 1 from
    ⟨by linarith,by linarith [neg_le_abs t]⟩),neg_mul,neg_sq]

theorem mill_signed_lp (ht : |t| ≤ 0.012) (d : ℝ) :
    MemLp (fun x => x) 2 (millSignal t d) :=
  (mill_signed_band ht d).second (by linarith)

theorem millFlux_neg (ht : |t| ≤ 0.012) (d x : ℝ) :
    millFlux (-t) d (-x) = millFlux t d x := by
  let _ := (mill_signed_band ht d).1
  have hi := (mill_signed_lp ht d).integrable (by norm_num)
  have ha := integral_add_compl (measurableSet_Ioi (a := x)) hi
  rw [mill_signed_mean ht] at ha
  have he : (fun z : ℝ => (Ioi (-x)).indicator (fun y => y) (-z)) =ᵐ[millSignal t d]
      (fun z => -((Ioi x)ᶜ.indicator (fun y => y) z)) := by
    filter_upwards [(mill_signed_band ht d).ac_standard.ae_le (normal_avoid x)] with z hz
    rcases lt_or_gt_of_ne hz with h|h
    · simp [h,h.le]
    · simp [h,not_lt.mpr h.le]
  rw [millFlux,mill_signed_reflect ht,← integral_indicator measurableSet_Ioi,
    integral_map (show Measurable (fun z : ℝ => -z) from measurable_neg).aemeasurable
      (measurable_id'.indicator measurableSet_Ioi).aestronglyMeasurable,
    integral_congr_ae he,integral_neg,integral_indicator measurableSet_Ioi.compl,millFlux]
  linarith

end
end V8.RealModel
