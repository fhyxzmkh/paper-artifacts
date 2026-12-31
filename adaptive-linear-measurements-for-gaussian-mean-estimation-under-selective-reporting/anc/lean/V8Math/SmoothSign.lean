import V8Math.TailDerivatives
import V8Math.ParamControl

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def corrSd (r : ℝ) := √(1-r^2)
def corrArg (v r x : ℝ) := (v+r*x)/corrSd r
def smoothSign (v r x : ℝ) := oddGaussianTail (corrArg v r x)
def signKernel (v r x : ℝ) := tailSlope (corrArg v r x)/corrSd r
def signKernelSlope (v r x : ℝ) := r*tailCurvature (corrArg v r x)/(corrSd r)^2
def signChange (v r x : ℝ) := x*signKernel v r x - signKernelSlope v r x

variable {r : ℝ}

theorem corrSd_sq (hr : |r| ≤ 0.8) : corrSd r^2 = 1-r^2 := by
  rw [corrSd,Real.sq_sqrt (by nlinarith [sq_abs r,abs_nonneg r])]

theorem corrSd_lower (hr : |r| ≤ 0.8) : 0.6 ≤ corrSd r := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_abs r,abs_nonneg r]

theorem corrSd_pos (hr : |r| ≤ 0.8) : 0 < corrSd r :=
  lt_of_lt_of_le (by norm_num) (corrSd_lower hr)

theorem corrSd_deriv (hr : |r| ≤ 0.8) : HasDerivAt corrSd (-r/corrSd r) r := by
  have h0 : 0 < 1-r^2 := by nlinarith [sq_abs r,abs_nonneg r]
  have h := (((hasDerivAt_id' r).pow 2).const_sub 1).sqrt h0.ne'
  norm_num at h
  unfold corrSd
  convert h using 1
  ring

theorem smoothSign_x (v r x : ℝ) :
    HasDerivAt (smoothSign v r) (r*signKernel v r x) x := by
  have ha : HasDerivAt (corrArg v r) (r/corrSd r) x := by
    unfold corrArg
    simpa only [mul_one] using
      ((((hasDerivAt_id' x).const_mul r).const_add v).div_const (corrSd r))
  have hd : HasDerivAt oddGaussianTail (tailSlope (corrArg v r x)) (corrArg v r x) :=
    dOddGaussianTail _
  rw [signKernel,show r*(tailSlope (corrArg v r x)/corrSd r) =
      tailSlope (corrArg v r x)*(r/corrSd r) by ring]
  exact hd.comp x ha

theorem signKernel_x (v r x : ℝ) :
    HasDerivAt (signKernel v r) (signKernelSlope v r x) x := by
  have ha : HasDerivAt (corrArg v r) (r/corrSd r) x := by
    unfold corrArg
    simpa only [mul_one] using
      ((((hasDerivAt_id' x).const_mul r).const_add v).div_const (corrSd r))
  have hd := ((dTailSlope (corrArg v r x)).comp x ha).div_const (corrSd r)
  convert hd using 1
  · rfl
  · rw [signKernelSlope,tailCurvature]
    ring

theorem smoothSign_r (v x : ℝ) (hr : |r| ≤ 0.8) :
    HasDerivAt (fun t => smoothSign v t x) (signChange v r x) r := by
  have hp := corrSd_pos hr
  have ha : HasDerivAt (fun t => corrArg v t x)
      ((x*corrSd r-(v+r*x)*(-r/corrSd r))/corrSd r^2) r := by
    have h := (((hasDerivAt_id' r).mul_const x).const_add v).fun_div
      (corrSd_deriv hr) hp.ne'
    simpa only [corrArg,one_mul] using h
  have hd : HasDerivAt oddGaussianTail (tailSlope (corrArg v r x)) (corrArg v r x) :=
    dOddGaussianTail _
  convert hd.comp r ha using 1
  · rfl
  · unfold signChange signKernel signKernelSlope tailCurvature corrArg
    field_simp

end
end V8.RealModel
