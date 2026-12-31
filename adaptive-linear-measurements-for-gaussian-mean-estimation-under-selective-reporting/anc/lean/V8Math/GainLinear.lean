import V8Math.GainTest

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem gainF_centered : (∫ x, gainF x*x ∂standardG) = 0 := by
  have he := gainT_test measurable_id' standardG_memLp
    (by rw [integral_id_gaussianReal])
  exact he.symm.trans gainT_sum

theorem gainF_full : (∫ x, gainF x*rawSignScore x ∂standardG) = gainInfo :=
  (gainT_test rawSignScore_meas rawSignScore_lp rawSignScore_mean).symm.trans gainT_full

theorem score_sign_moment {f : ℝ → ℝ} {c : ℝ} (hf : MemLp f 2 standardG)
    (hc : (∫ x, f x*x ∂standardG) = 0)
    (hs : (∫ x, f x*rawSignScore x ∂standardG) = c) :
    (∫ x, f x*signStep x ∂standardG) = -c := by
  have hi : Integrable (fun x => f x*x) standardG := hf.integrable_mul standardG_memLp
  have he (x) : f x*rawSignScore x = capBiasUnit*(f x*x)-f x*signStep x := by
    unfold rawSignScore;ring
  simp_rw [he] at hs
  rw [integral_sub (hi.const_mul _) (show Integrable (fun x => f x*signStep x) standardG
    from hf.integrable_mul signStep_lp),integral_const_mul,hc] at hs
  linarith

theorem gainF_sign : (∫ x, gainF x*signStep x ∂standardG) = -gainInfo :=
  score_sign_moment gainF_lp gainF_centered gainF_full

theorem raw_sign_moment : (∫ x, rawSignScore x*signStep x ∂standardG) = -signVariance := by
  apply score_sign_moment rawSignScore_lp
  · simp_rw [mul_comm (rawSignScore _),rawSignScore_centered]
  · simp_rw [← sq,raw_score_second]

end
end V8.RealModel
