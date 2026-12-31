import V8Math.GainRead

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem gainT_conditional {f : ℝ × ℝ → ℝ} (mf : Measurable f)
    (hf : MemLp (fun p => f (gainRead p)) 2 groupG) :
    (∫ p, (gainFull p-gainT p)*f (gainRead p) ∂groupG) = 0 := by
  have hi : Integrable (fun p => (gainFull p-gainT p)*f (gainRead p)) groupG :=
    (gainFull_four.second.sub gainT_four.second).integrable_mul hf
  have hj : Integrable (fun p => (gainFull (turnPair p)-gainT (turnPair p))*
      f (gainRead (turnPair p))) groupG := turnPair_preserving.integrable_comp_of_integrable hi
  rw [preserved_integral (f := fun p => (gainFull p-gainT p)*f (gainRead p))
    turnPair_preserving ((gainFull_meas.sub gainT_meas).mul (mf.comp gainRead_meas)),
    integral_prod _ hj]
  simp_rw [fun v => gain_slice_residual v f,integral_zero]

theorem gainT_full : (∫ p, gainT p * gainFull p ∂groupG) = gainInfo := by
  have h := gainT_conditional gainDecode_meas (by simp_rw [gain_feasible];exact gainT_four.second)
  have he (p : Group3) : (gainFull p - gainT p)*gainT p = gainT p*gainFull p-gainT p^2 :=
    by ring
  have hi : Integrable (fun p => gainT p*gainFull p) groupG :=
    gainT_four.second.integrable_mul gainFull_four.second
  simp_rw [gain_feasible,he] at h
  rw [integral_sub hi gainT_four.second.integrable_sq,gainT_second] at h
  exact sub_eq_zero.mp h

theorem gainMean_centered : (∫ x, x*gainMean x ∂standardG) = 0 := by
  have he (x) : x*gainMean x = (√2*capBiasUnit)*x^2-2*(x*oddGaussianTail x) := by
    unfold gainMean;ring
  have hi : Integrable (fun x => x*oddGaussianTail x) standardG :=
    standardG_memLp.integrable_mul oddGaussianTail_lp
  simp_rw [he]
  rw [integral_sub (standardG_memLp.integrable_sq.const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul,standardG_second,oddGaussianTail_first,halfNoise_eq_div]
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

end
end V8.RealModel
