import V8Math.SteinDifference

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

variable {d t z : ℝ}

theorem millRamp_lip (hd : 0 < d) (x y : ℝ) :
    |millRamp d x-millRamp d y| ≤ |x-y|/d := by
  unfold millRamp
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le
    (by rw [sub_self,abs_zero];positivity) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le
    (by rw [sub_self,abs_zero];positivity) ?_)
  rw [← sub_div,abs_div,abs_of_pos hd]

theorem millRamp_derivative (hd : 0 < d) (hz : |z| ≠ d) :
    HasDerivAt (millRamp d) (rampSlope d z) z := by
  rcases lt_or_gt_of_ne hz with h|h
  · rw [rampSlope,ite_eq_left h]
    apply ((hasDerivAt_id' z).div_const d).congr_of_eventuallyEq
    filter_upwards [continuousAt_id.abs.eventually (gt_mem_nhds h)] with y hy
    exact millRamp_mid hd (le_of_lt hy)
  rw [rampSlope,ite_eq_right (not_lt.mpr h.le)]
  rcases lt_abs.mp h with hr|hl
  · apply (hasDerivAt_const z (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with y hy
    exact millRamp_high hd (le_of_lt hy)
  apply (hasDerivAt_const z (-1:ℝ)).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (by linarith : z < -d)] with y hy
  have e := millRamp_high hd (by change y < -d at hy;linarith : d ≤ -y)
  rw [millRamp_odd] at e
  linarith

theorem rampLog_formula (ht : |t| ≤ 0.012) (d x : ℝ) :
    log (millDensity t d x) = t*millBeta d*x-(t*millBeta d)^2/2 +
      log (rampWeight t d (x-t*millBeta d)) := by
  rw [millDensity_eq,shiftLikelihood,Real.log_mul (exp_pos _).ne'
    (rampWeight_pos ht _ _).ne',log_exp]

theorem rampLog_derivative (ht : |t| ≤ 0.012) (hd : 0 < d) {x : ℝ}
    (hz : |x-t*millBeta d| ≠ d) :
    HasDerivAt (fun y => log (millDensity t d y)) (rampScore t d x) x := by
  let b := t*millBeta d
  have hi := hasDerivAt_id' x
  have hm : HasDerivAt (fun y => millRamp d (y-b)) (rampSlope d (x-b)*1) x := by
    have h := (millRamp_derivative hd hz).comp x (hi.sub_const b)
    exact h
  have hw : HasDerivAt (fun y => rampWeight t d (y-b)) (-(t*rampSlope d (x-b))) x := by
    simpa only [mul_one,rampWeight] using (hm.const_mul t).const_sub 1
  simp_rw [rampLog_formula ht]
  convert ((hi.const_mul b).sub_const (b^2/2)).add (hw.log (rampWeight_pos ht _ _).ne') using 1
  unfold rampScore b
  ring

theorem rampLog_ae (ht : |t| ≤ 0.012) (hd : 0 < d) :
    ∀ᵐ x ∂millSignal t d,
    HasDerivAt (fun y => log (millDensity t d y)) (rampScore t d x) x := by
  apply (mill_signed_band ht d).ac_standard.ae_le
  filter_upwards [normal_avoid (d+t*millBeta d),normal_avoid (-d+t*millBeta d)] with x h₁ h₂
  apply rampLog_derivative ht hd
  rcases le_total 0 (x-t*millBeta d) with h|h
  · rw [abs_of_nonneg h];intro he;apply h₁;linarith
  rw [abs_of_nonpos h];intro he;apply h₂;linarith

end
end V8.RealModel
