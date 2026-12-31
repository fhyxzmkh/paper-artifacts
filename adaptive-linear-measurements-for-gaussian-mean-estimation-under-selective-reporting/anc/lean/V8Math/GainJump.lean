import V8Math.GainMove

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem raw_score_abs : (∫ x, |rawSignScore x| ∂standardG) ≤ 0.7 := by
  have hi : Integrable (fun x => rawSignScore x^2+1) standardG :=
    rawSignScore_lp.integrable_sq.add (integrable_const _)
  have h := integral_mono (raw_score_fourLp.integrable.abs.const_mul (2:ℝ)) hi
    (fun x => show 2*|rawSignScore x| ≤ rawSignScore x^2+1 by
      nlinarith [sq_nonneg (|rawSignScore x|-1),sq_abs (rawSignScore x)])
  rw [integral_const_mul,integral_add rawSignScore_lp.integrable_sq (integrable_const _),
    raw_score_second,integral_const,probReal_univ,one_smul,signVariance] at h
  linarith [biasUnit_bounds.1]

theorem gainJump_int (l r t : ℝ) : Integrable (gainJump l r t) groupG := by
  have hi : Integrable (fun p : Group3 => 2+|rawSignScore p.2.2|) groupG :=
    (integrable_const _).add
      (groupRight_preserving.integrable_comp_of_integrable raw_score_fourLp.integrable.abs)
  have hm : Measurable groupU := by unfold groupU;fun_prop
  have he (p : Group3) : gainJump l r t p =
      (groupU ⁻¹' gateStrip l r (√2*t)).indicator (fun q => 2+|rawSignScore q.2.2|) p := by
    simp only [gainJump,indicator,mem_preimage]
    by_cases he : groupU p ∈ gateStrip l r (√2*t) <;> simp [he]
  rw [funext he]
  exact hi.indicator (hm (gateStrip_meas _ _ _))

theorem gainJump_mean (l r t : ℝ) :
    (∫ p, gainJump l r t p ∂groupG) ≤ (2*capBiasUnit*(√2*|t|))*2.7 := by
  let W := gateStrip l r (√2*t)
  have hw : MeasurableSet W := gateStrip_meas _ _ _
  have h : Measurable (W.indicator (fun _ => (1:ℝ))) := measurable_const.indicator hw
  have hu : Measurable groupU := by unfold groupU;fun_prop
  have hm : Measurable (gainJump l r t) := (h.comp hu).mul
    (measurable_const.add (continuous_abs.measurable.comp (rawSignScore_meas.comp groupRight_preserving.measurable)))
  rw [preserved_integral (measurePreserving_prodAssoc standardG standardG standardG) hm]
  change (∫ p, W.indicator (fun _ => (1:ℝ)) (gainU p.1)*(2+|rawSignScore p.2|)
      ∂planeG.prod standardG) ≤ _
  rw [integral_prod_mul (fun v => W.indicator (fun _ => (1:ℝ)) (gainU v))
    (fun y => 2+|rawSignScore y|),← preserved_integral gainU_preserves h,
    integral_indicator_const _ hw,smul_eq_mul,mul_one,
    integral_add (integrable_const _) raw_score_fourLp.integrable.abs,integral_const,
    probReal_univ,one_smul]
  have hc := gateStrip_cost l r (√2*t)
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hc
  have hb := biasUnit_pos
  exact mul_le_mul hc (by linarith [raw_score_abs]) (add_nonneg (by norm_num)
    (integral_nonneg (fun _ => abs_nonneg _))) (by positivity)

end
end V8.RealModel
