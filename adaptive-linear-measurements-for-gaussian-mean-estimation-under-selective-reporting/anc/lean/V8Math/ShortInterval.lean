import V8Math.AxisParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology Interval

def tangentWeight (a k t : ℝ) := k*Real.tan (k*(t-(a+π/4)))

theorem tangentWeight_deriv {a k t : ℝ} (hk : k ∈ Ico (0:ℝ) 2) (ht : t ∈ Icc a (a+π/2)) :
    HasDerivAt (tangentWeight a k) (k^2+tangentWeight a k t^2) t := by
  have h1 : -(π/4) ≤ t-(a+π/4) := by linarith [ht.1]
  have h2 : t-(a+π/4) ≤ π/4 := by linarith [ht.2]
  have hm : k*(t-(a+π/4)) ∈ Ioo (-(π/2)) (π/2) := by
    have hh := mul_lt_mul_of_pos_right hk.2 pi_pos
    exact ⟨by linarith [mul_le_mul_of_nonneg_left h1 hk.1],
      by linarith [mul_le_mul_of_nonneg_left h2 hk.1]⟩
  let v := k*(t-(a+π/4))
  have hv : Real.cos v ≠ 0 := (Real.cos_pos_of_mem_Ioo hm).ne'
  have hi : 1/(Real.cos v)^2 = 1+Real.tan v ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    linarith [Real.sin_sq_add_cos_sq v]
  have h := ((Real.hasDerivAt_tan hv).comp t
    (((hasDerivAt_id' t).sub_const (a+π/4)).const_mul k)).const_mul k
  rw [hi] at h
  convert h using 1
  · rfl
  · change k^2+(k*Real.tan v)^2 = _
    ring

theorem short_interval_bound {f d : ℝ → ℝ} {a k : ℝ} (hk : k ∈ Ico (0:ℝ) 2)
    (hd : ∀ t, HasDerivAt f (d t) t) (hc : Continuous d)
    (hl : f a = 0) (hr : f (a+π/2) = 0) :
    k^2*(∫ t in a..a+π/2, f t ^ 2) ≤ ∫ t in a..a+π/2, d t ^ 2 := by
  let b := a+π/2
  let w := tangentWeight a k
  let g := fun t => w t * f t^2
  let v := fun t => (k^2+w t^2)*f t^2 + w t*(2*f t*d t)
  have hab : a ≤ b := by unfold b;linarith [pi_pos]
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have cw : ContinuousOn w (Icc a b) :=
    fun _ ht => (tangentWeight_deriv hk ht).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (Icc a b) := by
    unfold v
    fun_prop
  have hv : IntervalIntegrable v volume a b := cv.intervalIntegrable_of_Icc hab
  have hg (t) (ht : t ∈ uIcc a b) : HasDerivAt g (v t) t := by
    rw [uIcc_of_le hab] at ht
    have h : HasDerivAt w (k^2+w t^2) t := tangentWeight_deriv hk ht
    have h2 := (hd t).pow 2
    norm_num at h2
    exact h.mul h2
  have he : (∫ t in a..b, v t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg hv]
    simp [g,b,hl,hr]
  have hi : IntervalIntegrable (fun t => d t ^ 2) volume a b := (hc.pow 2).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun t => k^2*f t ^ 2) volume a b :=
    (continuous_const.mul (cf.pow 2)).intervalIntegrable _ _
  have hh : IntervalIntegrable (fun t => d t^2+v t) volume a b := hi.add hv
  have h := intervalIntegral.integral_mono_on hab hj hh (fun t _ => by
    unfold v
    linarith only [sq_nonneg (d t+w t*f t)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi hv,he,add_zero] at h
  exact h

end
end V8.RealModel
