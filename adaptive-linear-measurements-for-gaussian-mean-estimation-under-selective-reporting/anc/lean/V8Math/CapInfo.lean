import V8Math.WindowMass

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem window_correction_lower :
    windowCorrection ≤ ∫ v in windowSet, pairScoreVariance-capW v ∂standardG := by
  rw [window_integral,windowCorrection,← window_average_exact,← intervalIntegral.integral_const_mul]
  have hc : Continuous (fun v => phi 0 * (windowGap v * lowerCubic (v^2/2))) := by
    unfold windowGap gainPolynomial lowerCubic
    fun_prop
  have hd : Continuous (fun v => phi v * (pairScoreVariance-capW v)) :=
    phi_cont.mul (continuous_const.sub capW_cont)
  exact intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable _ _)
    (hd.intervalIntegrable _ _) (fun v hv => windowGain_lower_point ((mem_windowSet v).mp hv))

theorem capInfo_numeric :
    0.13716510 < 2*pairScoreVariance + windowCorrection ∧
    2*pairScoreVariance + windowCorrection ≤ capInfo ∧
    capInfo ≤ (2+windowProb)*pairScoreVariance ∧ (2+windowProb)*pairScoreVariance < 0.144 := by
  refine ⟨window_average_lower,add_le_add le_rfl window_correction_lower,?_,?_⟩
  · have hi : IntegrableOn (fun v => pairScoreVariance-capW v) windowSet standardG :=
      (continuous_const.sub capW_cont).integrableOn_Icc
    have hj : IntegrableOn (fun _ => pairScoreVariance) windowSet standardG :=
      (integrable_const _).integrableOn
    have hh := setIntegral_mono_on hi hj windowSet_meas
      (fun v _ => sub_le_self _ (capW_nonneg v))
    rw [setIntegral_const,smul_eq_mul] at hh
    rw [capInfo,windowProb,add_mul]
    exact add_le_add le_rfl hh
  · have hp : 0 ≤ windowProb := measureReal_nonneg
    exact lt_of_le_of_lt (mul_le_mul (add_le_add le_rfl windowProb_bound)
      pairScoreVariance_band.2.le (by linarith [pairScoreVariance_sharp]) (by norm_num)) (by norm_num)

theorem capInfo_bounds : 0.13716510 < capInfo ∧ capInfo < 0.144 :=
  ⟨capInfo_numeric.1.trans_le capInfo_numeric.2.1,
    capInfo_numeric.2.2.1.trans_lt capInfo_numeric.2.2.2⟩

end
end V8.RealModel
