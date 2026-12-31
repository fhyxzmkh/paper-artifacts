import V8Math.RampSigned

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {t d : ℝ}

theorem mill_signed_density (ht : |t| ≤ 0.012) (d : ℝ) :
    millSignal t d = standardG.withDensity (fun x => ENNReal.ofReal (millDensity t d x)) := by
  have h : ProjectedDensity id (shapeLaw t (millTilt d)) standardG (shapeWeight t (millTilt d)) := by
    refine ⟨(millTilt_shape d).weightMeas _,fun z => ?_,Measure.map_id⟩
    rw [← rampWeight_eq]
    exact (rampWeight_pos ht _ _).le
  exact (h.translateReal (t*millBeta d)).2.2

theorem rampPDF_eq (t d x : ℝ) : rampPDF t d x = phi x * millDensity t d x := by
  have h (a : ℝ) : phi (x-a) = phi x * shiftLikelihood a x := by
    rw [phi_eq,phi_eq,shiftLikelihood,mul_assoc,← Real.exp_add]
    congr 2
    ring
  rw [rampPDF,millDensity_eq,h,mul_assoc]

theorem mill_signal_pdf (ht : |t| ≤ 0.012) (d : ℝ) :
    millSignal t d = volume.withDensity (fun x => ENNReal.ofReal (rampPDF t d x)) := by
  have he : standardG = volume.withDensity (fun x => ENNReal.ofReal (phi x)) :=
    gaussianReal_of_var_ne_zero 0 (by norm_num : (1:NNReal) ≠ 0)
  rw [mill_signed_density ht,he,← withDensity_mul _ phi_cont.measurable.ennreal_ofReal
    (millDensity_cont t d).measurable.ennreal_ofReal]
  apply withDensity_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only
    rw [Pi.mul_apply,rampPDF_eq,ENNReal.ofReal_mul (phi_pos x).le]

theorem mill_signal_integrable (ht : |t| ≤ 0.012) {f : ℝ → ℝ} :
    Integrable f (millSignal t d) ↔ Integrable (fun x => f x*rampPDF t d x) := by
  rw [mill_signal_pdf ht,integrable_withDensity_iff (rampPDF_cont _ _).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun x => ENNReal.toReal_ofReal (rampPDF_pos ht d x).le]

theorem mill_signal_integral (ht : |t| ≤ 0.012) (d : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂millSignal t d) = ∫ x, f x*rampPDF t d x := by
  rw [mill_signal_pdf ht,integral_withDensity_eq_integral_toReal_smul
    (rampPDF_cont _ _).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun x => ENNReal.toReal_ofReal (rampPDF_pos ht d x).le,smul_eq_mul,
    mul_comm (rampPDF _ _ _)]

theorem mill_shift_integral (ht : |t| ≤ 0.012) (d : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂millSignal t d) =
      ∫ z, f (z+t*millBeta d)*rampWeight t d z ∂standardG := by
  rw [millSignal,integral_map (measurable_id'.add_const _).aemeasurable hf.aestronglyMeasurable,
    shapeLaw,← rampWeight_eq,integral_withDensity_eq_integral_toReal_smul
      (show Measurable (rampWeight t d) by rw [rampWeight_eq];exact (millTilt_shape d).weightMeas t).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun x => ENNReal.toReal_ofReal (rampWeight_pos ht d x).le,smul_eq_mul,
    mul_comm (rampWeight _ _ _)]

end
end V8.RealModel
