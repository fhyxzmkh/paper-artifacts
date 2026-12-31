import V8Math.WitnessCross
import V8Math.BayesRank

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory
namespace ThreePiece

theorem likelihood_meas : Measurable (fun x => Real.exp (baseLog x + shiftLog x)) :=
  (log_meas.add (by unfold shiftLog;fun_prop)).exp

theorem likelihood_identity (x : ℝ) :
    gaussianPDFReal 0.3 1 x * weight x = gaussianPDFReal bias varianceNN x *
      Real.exp (baseLog x + shiftLog x) := by
  rw [baseLog_eq,sub_eq_add_neg,add_assoc (Real.log (weight x) + Real.log witnessSD) (-logShape x) (shiftLog x)]
  have he : -(x-bias)^2/(2*0.93) + (-logShape x + shiftLog x) = -(x-0.3)^2/2 := by
    unfold logShape shiftLog
    ring
  have hv : 0 < √(0.93:ℝ) := sd_pos
  rw [Real.exp_add,Real.exp_add,Real.exp_log (weight_pos _),Real.exp_log sd_pos]
  simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,show (varianceNN:ℝ) = 0.93 from rfl,
    Real.sqrt_mul (by positivity : 0 ≤ 2*π),witnessSD]
  rw [mul_mul_mul_comm _ (Real.exp (-(x-bias)^2/(2*0.93))),← Real.exp_add,he,mul_inv]
  field_simp

theorem shifted_likelihood :
    law = (gaussianReal bias varianceNN).withDensity
      (fun x => ENNReal.ofReal (Real.exp (baseLog x + shiftLog x))) := by
  rw [law,latent,gaussianReal_of_var_ne_zero _ one_ne_zero,
    gaussianReal_of_var_ne_zero _ var_pos.ne',
    ← withDensity_mul _ (measurable_gaussianPDF _ _) weight_meas.ennreal_ofReal,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) likelihood_meas.ennreal_ofReal]
  apply withDensity_congr_ae
  apply ae_of_all
  intro x
  simp only [Pi.mul_apply,gaussianPDF,← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    likelihood_identity]

theorem shifted_KL : klDiv law (gaussianReal bias varianceNN) = ENNReal.ofReal divergence := by
  let _ := law_prob
  have ha : law ≪ gaussianReal bias varianceNN := by
    rw [shifted_likelihood]
    exact withDensity_absolutelyContinuous _ _
  have hh : llr law (gaussianReal bias varianceNN) =ᵐ[law] (fun x => baseLog x + shiftLog x) := by
    apply ha.ae_le
    rw [shifted_likelihood]
    filter_upwards [Measure.rnDeriv_withDensity (gaussianReal bias varianceNN)
      likelihood_meas.ennreal_ofReal] with x hx
    rw [llr,hx,ENNReal.toReal_ofReal (Real.exp_pos _).le,Real.log_exp]
  have hi : Integrable (llr law (gaussianReal bias varianceNN)) law :=
    (baseLog_int.add shiftLog_int).congr hh.symm
  rw [klDiv_of_ac_of_integrable ha hi,integral_congr_ae hh,log_mean,
    probReal_univ,probReal_univ,add_sub_cancel_right]

theorem centered_KL : klDiv centered refLaw = ENNReal.ofReal divergence := by
  let _ := law_prob
  let _ := centered_band.1
  rw [← shifted_KL]
  apply le_antisymm
  · have h := klDiv_map_le law (gaussianReal bias varianceNN)
      (measurable_id'.add_const (-bias))
    rw [gaussianReal_map_add_const,add_neg_cancel] at h
    exact h
  · have h := klDiv_map_le centered refLaw (measurable_id'.add_const bias)
    rw [centered,Measure.map_map (measurable_id'.add_const _) (measurable_id'.add_const _),
      show (fun x => x+bias) ∘ (fun x => x + -bias) = id by funext x;simp,
      Measure.map_id,gaussianReal_map_add_const,zero_add] at h
    exact h

theorem centered_bounds : 0.000723 < (klDiv centered refLaw).toReal ∧
    (klDiv centered refLaw).toReal < 0.000724 := by
  rw [centered_KL,ENNReal.toReal_ofReal (show 0 ≤ divergence by linarith [divergence_bounds.1])]
  exact divergence_bounds

theorem fixed_hundred (N : ℕ) : 0.065 < fixedMinimax N 100 (1/2) := by
  obtain ⟨hl,hu⟩ := bias_bounds
  have hb : 0.3-bias ∈ Icc (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hk : klDiv centered refLaw ≤ ENNReal.ofReal 0.00074 := by
    rw [centered_KL]
    exact ENNReal.ofReal_le_ofReal (by linarith [divergence_bounds.2])
  refine lt_of_lt_of_le ?_ (bayesrank N 100 var_pos (by norm_num) hb centered_band centered_mean hk)
  have hp : (0.277:ℝ)^2 ≤ (0.3-bias)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  norm_num at hp ⊢
  linarith

end ThreePiece

end
end V8.RealModel
