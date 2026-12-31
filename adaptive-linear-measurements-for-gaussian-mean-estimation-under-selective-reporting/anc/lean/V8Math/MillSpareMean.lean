import V8Math.MillGate

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {P R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure R] {t : ℝ}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure R] in
theorem mill_raw_abs (hp : MillLaw P) (hr : MillLaw R) :
    MeanCeiling (P.prod R) (fun p => |rawPair p|) 0.82 := by
  have he := rawPair_preserving.integrable_comp_of_integrable std_fourLp.integrable.abs
  have hi : Integrable (fun p => |rawPair p|) planeG := he
  have hh := (hp.prod hr).integral hi (fun _ => abs_nonneg _)
  have hv : (∫ p, |rawPair p| ∂planeG) = capBiasUnit := by
    rw [← preserved_integral rawPair_preserving continuous_id'.abs.measurable,standardG_abs]
  rw [hv] at hh
  exact ⟨(hp.prod hr).int hi,by linarith only [hh,biasUnit_upper]⟩

theorem mill_signal_abs (hp : MillLaw P) (hr : MillLaw R) (ht : |t| ≤ 0.022) :
    MeanCeiling (P.prod R) (fun p => |√2*capBiasUnit*millPair t p.1 p.2|) 1 := by
  have hb := ((mill_raw_abs hp hr).add (MeanCeiling.const _ 0.032)).scale
    (by norm_num : (0:ℝ) ≤ 1.13)
  have hm : Measurable (fun p : ℝ × ℝ => √2*capBiasUnit*millPair t p.1 p.2) := by
    unfold millPair;fun_prop
  apply (hb.relax (by norm_num : (1.13:ℝ)*(0.82+0.032) ≤ 1)).dominate (continuous_abs.measurable.comp hm)
  intro p
  have hs : √(2:ℝ) ≤ 1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hp' := biasUnit_pos
  simp only [Function.comp_apply]
  rw [abs_abs,abs_mul,abs_of_pos (by positivity : 0 < √2*capBiasUnit),millPair_raw]
  apply mul_le_mul _ _ (abs_nonneg _) (by norm_num)
  · exact (mul_le_mul hs biasUnit_upper hp'.le (by norm_num)).trans (by norm_num)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact add_le_add le_rfl ((mul_le_mul hs ht (abs_nonneg _) (by norm_num)).trans (by norm_num))

theorem mill_gain_abs (hp : MillLaw P) (hr : MillLaw R) (ht : |t| ≤ 0.022) :
    MeanCeiling (P.prod R) (fun p => |gainMean (millPair t p.1 p.2)|) 3 := by
  have hh := (mill_signal_abs hp hr ht).add (MeanCeiling.const _ 2)
  have hm : Measurable (fun p : ℝ × ℝ => millPair t p.1 p.2) := by unfold millPair;fun_prop
  apply (hh.relax (by norm_num : (1:ℝ)+2 ≤ 3)).dominate
    (continuous_abs.measurable.comp (gainMean_meas.comp hm))
  intro p
  simp only [Function.comp_apply]
  rw [abs_abs,gainMean]
  apply (abs_sub _ _).trans
  rw [abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact add_le_add le_rfl (mul_le_of_le_one_right (by norm_num) (oddGaussianTail_bound _))

end
end V8.RealModel
