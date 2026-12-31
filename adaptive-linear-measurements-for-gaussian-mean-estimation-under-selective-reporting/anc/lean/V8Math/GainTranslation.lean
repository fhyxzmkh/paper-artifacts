import V8Math.GainJump

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem gainT_translation (t : ℝ) :
    (∫ p, |gainT (translateTriple t p)-gainT p| ∂groupG) ≤ 14*|t| := by
  obtain ⟨l,r,_,_,h⟩ := gain_cuts
  have h₂ : MeasurePreserving (fun p : Group3 => p.2.1) groupG standardG :=
    (measurePreserving_fst (ν := standardG)).comp measurePreserving_snd
  have hi : Integrable (fun p : Group3 => signCost t p.1) groupG :=
    measurePreserving_fst.integrable_comp_of_integrable (signCost_int t)
  have hj : Integrable (fun p : Group3 => signCost t p.2.1) groupG :=
    h₂.integrable_comp_of_integrable (signCost_int t)
  have hk : Integrable (fun p : Group3 => signCost t p.2.2) groupG :=
    groupRight_preserving.integrable_comp_of_integrable (signCost_int t)
  have hs : Integrable (fun p => gainMotion t p+gainJump l r t p) groupG :=
    ((((integrable_const _).add hi).add hj).add hk).add (gainJump_int l r t)
  have hm : Measurable (signCost t) := measurable_const.indicator (cutStrip_meas _ _)
  have hf : Integrable (fun p => gainT (translateTriple t p)-gainT p) groupG :=
    hs.mono' ((gainT_meas.comp (translateTriple_meas t)).sub gainT_meas).aestronglyMeasurable
      (ae_of_all _ (gainT_change h t))
  refine (integral_mono hf.abs hs (gainT_change h t)).trans ?_
  unfold gainMotion
  rw [integral_five (integrable_const _) hi hj hk (gainJump_int _ _ _),
    ← preserved_integral (measurePreserving_fst (ν := planeG)) hm,
    ← preserved_integral h₂ hm,← preserved_integral groupRight_preserving hm,
    integral_const,probReal_univ,one_smul]
  have hb : capBiasUnit ≤ 0.8 := by nlinarith [biasUnit_bounds.2.1]
  have hx := mul_le_mul_of_nonneg_right hb (abs_nonneg t)
  have hy := mul_le_mul_of_nonneg_right (mul_le_mul hb
    (show √2 ≤ (1.42:ℝ) from Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (Real.sqrt_nonneg _) (by norm_num)) (abs_nonneg t)
  linarith only [hx,hy,signCost_mean t,gainJump_mean l r t,abs_nonneg t]

theorem raw_translation (t : ℝ) :
    (∫ x, |rawSignScore (x+t)-rawSignScore x| ∂standardG) ≤ 2*capBiasUnit*|t| := by
  have hs : Integrable (fun x => capBiasUnit*|t|+signCost t x) standardG :=
    (integrable_const _).add (signCost_int t)
  have hf : Integrable (fun x => rawSignScore (x+t)-rawSignScore x) standardG :=
    hs.mono' ((rawSignScore_meas.comp (measurable_id'.add_const t)).sub
      rawSignScore_meas).aestronglyMeasurable (ae_of_all _ fun x => raw_score_change x t)
  refine (integral_mono hf.abs hs (fun x => raw_score_change x t)).trans ?_
  rw [integral_add (integrable_const _) (signCost_int t),integral_const,probReal_univ,one_smul]
  linarith only [signCost_mean t]

end
end V8.RealModel
