import V8Math.SignLog

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory
variable {t : ℝ}

theorem signalLog_mean (ht : |t| ≤ 1/2) :
    Integrable (fun x => log (signalLikelihood t x)) (signSignal t) ∧
    (∫ x, log (signalLikelihood t x) ∂signSignal t) = signEntropy t := by
  have hb := signSignal_inBand ht (by norm_num)
  let _ := hb.1
  have hm : Measurable (fun x => log (signWeight t (x-t*capBiasUnit))) :=
    ((signWeight_meas _).comp (measurable_id'.sub_const _)).log
  have hi := ((signLog_bdd t).comp (fun x => x-t*capBiasUnit)).integrable (μ := signSignal t) hm
  have hj := ((hb.second (by norm_num)).integrable (by norm_num)).const_mul (t*capBiasUnit)
  have hk : Integrable (fun x => t*capBiasUnit*x - (t*capBiasUnit)^2/2) (signSignal t) :=
    hj.sub (integrable_const _)
  simp_rw [signalLog_formula ht]
  refine ⟨hk.add hi,?_⟩
  rw [integral_add hk hi,integral_sub hj (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul,signSignal_mean (by linarith),signLog_shift (by linarith),signEntropy]
  ring

theorem sign_KL (ht : |t| ≤ 1/2) :
    klDiv (signSignal t) standardG = ENNReal.ofReal (signEntropy t) ∧ 0 ≤ signEntropy t := by
  have hb := signSignal_inBand ht (by norm_num)
  let _ := hb.1
  have ha := hb.ac_standard
  have hh : llr (signSignal t) standardG =ᵐ[signSignal t] (fun x => log (signalLikelihood t x)) := by
    apply ha.ae_le
    rw [signSignal_density]
    filter_upwards [Measure.rnDeriv_withDensity standardG
      (signalLikelihood_meas t).ennreal_ofReal] with x hx
    rw [llr,hx,ENNReal.toReal_ofReal (signalLikelihood_nonneg (by linarith) x)]
  obtain ⟨hi,he⟩ := signalLog_mean ht
  have hj := hi.congr hh.symm
  have hn := integral_llr_add_sub_measure_univ_nonneg ha hj
  rw [integral_congr_ae hh,he,probReal_univ,probReal_univ,add_sub_cancel_right] at hn
  rw [klDiv_of_ac_of_integrable ha hj,integral_congr_ae hh,he,probReal_univ,probReal_univ,
    add_sub_cancel_right]
  exact ⟨rfl,hn⟩

theorem sign_entropy_even (t : ℝ) : signEntropy (-t) = signEntropy t := by
  simp only [signEntropy,twoPointEntropy,← sub_eq_add_neg,sub_neg_eq_add,neg_mul,neg_sq]
  ring

theorem sign_fixed (h : t ∈ Ioc (0:ℝ) (1/2)) (N m : ℕ) :
    (t*capBiasUnit)^2*(1-2*m*signEntropy t) ≤ fixedMinimax N m t := by
  have ht : |t| ≤ 1/2 := (abs_of_pos h.1).le.trans h.2
  have hu : t*capBiasUnit ∈ Icc (-1:ℝ) 1 := by
    have h1 := mul_pos h.1 biasUnit_pos
    have h2 := mul_le_of_le_one_right h.1.le biasUnit_bounds.2.2.2
    exact ⟨by linarith,by linarith [h.2]⟩
  exact bayesrank N m zero_lt_one (sign_KL ht).2 hu
    (signSignal_inBand (abs_of_pos h.1).le (by linarith [h.2]))
    (signSignal_mean (by linarith)) (sign_KL ht).1.le

end
end V8.RealModel
