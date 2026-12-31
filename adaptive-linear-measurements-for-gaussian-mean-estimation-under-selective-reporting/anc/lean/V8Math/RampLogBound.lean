import V8Math.RampSmooth

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem ramp_log_lip {x y : ℝ} (hx : 0.988 ≤ x) (hy : 0.988 ≤ y) :
    |log x-log y| ≤ 2*|x-y| := by
  have h {v w : ℝ} (hv : 0.988 ≤ v) (hw : 0.988 ≤ w) :
      log v-log w ≤ 2*|v-w| := by
    have hp : 0 < v := by linarith
    have hq : 0 < w := by linarith
    rw [← Real.log_div hp.ne' hq.ne']
    apply (log_le_sub_one_of_pos (div_pos hp hq)).trans
    rw [div_sub_one hq.ne',div_le_iff₀ hq]
    exact (le_abs_self _).trans (by
      linarith only [mul_le_mul_of_nonneg_left hw (abs_nonneg (v-w)),abs_nonneg (v-w)])
  refine abs_le.mpr ⟨?_,h hx hy⟩
  have h' := h hy hx
  rw [abs_sub_comm y x] at h'
  linarith

theorem rampLog_lip {t d : ℝ} (ht : |t| ≤ 0.012) (hd : 0 < d) (x y : ℝ) :
    |log (millDensity t d x)-log (millDensity t d y)| ≤
      (|t*millBeta d|+2/d)*|x-y| := by
  let b := t*millBeta d
  have hm : |rampWeight t d (x-b)-rampWeight t d (y-b)| ≤ |x-y|/d := by
    rw [rampWeight,rampWeight,sub_sub_sub_cancel_left,← mul_sub,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (ht.trans (by norm_num))).trans
    have h := millRamp_lip hd (y-b) (x-b)
    rwa [sub_sub_sub_cancel_right,abs_sub_comm y x] at h
  have hl := (ramp_log_lip (rampWeight_range ht d (x-b)).1 (rampWeight_range ht d (y-b)).1).trans
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2))
  rw [rampLog_formula ht,rampLog_formula ht,add_sub_add_comm,sub_sub_sub_cancel_right,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,add_mul,div_mul_eq_mul_div,mul_div_assoc]
  exact add_le_add le_rfl hl

end
end V8.RealModel
