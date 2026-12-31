import V8Math.GainInfluence

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {f : ℝ → ℝ}

theorem last_gain_test (hf : MemLp f 2 standardG) (h0 : (∫ x, f x ∂standardG) = 0)
    (a b c : ℝ) :
    (∫ x, (a+b*rawSignScore x)*(c+f x) ∂standardG) =
      a*c+b*∫ x, rawSignScore x*f x ∂standardG := by
  have he (x) : (a+b*rawSignScore x)*(c+f x) =
      (a*c+a*f x)+((b*c)*rawSignScore x+b*(rawSignScore x*f x)) := by ring
  have hi := (hf.integrable (by norm_num)).const_mul a
  have hj := raw_score_fourLp.integrable.const_mul (b*c)
  have hk : Integrable (fun x => b*(rawSignScore x*f x)) standardG :=
    (rawSignScore_lp.integrable_mul hf).const_mul b
  have h₁ : Integrable (fun x => a*c+a*f x) standardG := (integrable_const _).add hi
  have h₂ : Integrable (fun x => (b*c)*rawSignScore x+b*(rawSignScore x*f x)) standardG := hj.add hk
  simp_rw [he]
  rw [integral_add h₁ h₂,integral_add (integrable_const _) hi,
    integral_add hj hk,integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_const_mul,integral_const_mul,h0,rawSignScore_mean]
  ring

theorem gainT_test (mf : Measurable f) (hf : MemLp f 2 standardG)
    (h0 : (∫ x, f x ∂standardG) = 0) :
    (∫ p, gainT p*groupTest f p ∂groupG) = ∫ x, gainF x*f x ∂standardG := by
  have hm : Measurable (fun p => gainT p*groupTest f p) :=
    gainT_meas.mul (((mf.comp measurable_fst).add (mf.comp measurable_snd.fst)).add
      (mf.comp measurable_snd.snd))
  have hi : Integrable (fun p => gainT p*groupTest f p) groupG :=
    gainT_four.second.integrable_mul (groupTest_lp hf)
  have hp := measurePreserving_prodAssoc standardG standardG standardG
  have hj : Integrable (fun p : (ℝ × ℝ) × ℝ =>
      (gainBase p.1+gainGate p.1*rawSignScore p.2)*(pairTest f p.1+f p.2))
      (planeG.prod standardG) := by
    simpa only [Function.comp_def,gainT_decomp,groupTest,pairTest]
      using! hp.integrable_comp_of_integrable hi
  have ht : Integrable (fun p => gainBase p*pairTest f p) planeG :=
    gainBase_lp.integrable_mul (pairTest_lp hf)
  have hk : Integrable (fun x => marginalL gainBase x*f x) standardG :=
    (marginalL_lp gainBase_lp).integrable_mul hf
  have hl : Integrable (fun x => rawSignScore x*f x) standardG := rawSignScore_lp.integrable_mul hf
  have he (x) : gainF x*f x = 2*(marginalL gainBase x*f x)+(1-capBiasUnit)*(rawSignScore x*f x) :=
    by unfold gainF;ring
  rw [preserved_integral hp hm]
  simp_rw [gainT_decomp]
  change (∫ p, (gainBase p.1+gainGate p.1*rawSignScore p.2)*(pairTest f p.1+f p.2)
    ∂planeG.prod standardG) = _
  rw [integral_prod _ hj]
  simp_rw [last_gain_test hf h0,he]
  rw [integral_add ht ((gainGate_bound.integrable gainGate_meas).mul_const _),
    integral_mul_const,gainGate_mean,gainBase_test mf hf,integral_add (hk.const_mul _)
      (hl.const_mul _),integral_const_mul,integral_const_mul]

end
end V8.RealModel
