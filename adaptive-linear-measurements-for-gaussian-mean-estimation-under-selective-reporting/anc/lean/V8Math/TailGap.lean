import V8Math.RampNorm

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def tailGap (c x : ℝ) := tiltTranslate c oddGaussianTail x - oddGaussianTail x - c*raisedTail x

theorem tailGap_lp (c : ℝ) : MemLp (tailGap c) 2 standardG := by
  have hm : Measurable (fun x => oddGaussianTail (x+c)) :=
    oddGaussianTail_meas.comp (measurable_id.add_const c)
  have ht := tiltTranslate_lp c oddGaussianTail_meas
    (MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact oddGaussianTail_bound _))
  exact (ht.sub oddGaussianTail_lp).sub (raisedTail_lp.const_mul c)

theorem twiceRaised_cont : Continuous twiceRaised := by
  have hh : Continuous oddGaussianTail := continuous_iff_continuousAt.mpr
    fun x => (dOddGaussianTail x).continuousAt
  have hj : Continuous tailSlope := continuous_iff_continuousAt.mpr
    fun x => (dTailSlope x).continuousAt
  unfold twiceRaised quadHermite tailCurvature
  fun_prop

theorem tiltTail_cont (x : ℝ) : Continuous (fun a => tiltTranslate a twiceRaised x) := by
  have h := twiceRaised_cont
  unfold tiltTranslate shiftLikelihood
  fun_prop

theorem tiltTail_meas : Measurable (Function.uncurry (fun a => tiltTranslate a twiceRaised)) := by
  have h := twiceRaised_cont
  unfold Function.uncurry tiltTranslate shiftLikelihood
  fun_prop

theorem tailGap_integral {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    tailGap c x = ∫ a in Icc (0:ℝ) c, (c-a)*tiltTranslate a twiceRaised x := by
  let F := fun a => tiltTranslate a oddGaussianTail x + (c-a)*tiltTranslate a raisedTail x
  have hd (a : ℝ) : HasDerivAt F ((c-a)*tiltTranslate a twiceRaised x) a := by
    have h := (tiltTail_first x a).add
      (((hasDerivAt_id' a).const_sub c).mul (tiltTail_second x a))
    convert h using 1
    ring
  have hi : Continuous (fun a => (c-a)*tiltTranslate a twiceRaised x) :=
    (continuous_const.sub continuous_id).mul (tiltTail_cont x)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hc,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hd a) (hi.intervalIntegrable _ _)]
  have he (f : ℝ → ℝ) : tiltTranslate 0 f x = f x := by
    simp [tiltTranslate,shiftLikelihood]
  simp only [tailGap,F,sub_self,zero_mul,add_zero,he,sub_zero]
  ring

theorem tailGap_bound {c : ℝ} (hc : 0 < c) (hu : c ≤ 0.01) :
    gNorm (tailGap c) ≤ (c^2/2)*3.53 :=
  gNorm_ramp hc (by norm_num) tiltTail_meas tiltTail_cont
    (fun _ ha => tiltTail_second_bound ha.1 (ha.2.trans hu)) (tailGap_lp c) (tailGap_integral hc.le)

end
end V8.RealModel
