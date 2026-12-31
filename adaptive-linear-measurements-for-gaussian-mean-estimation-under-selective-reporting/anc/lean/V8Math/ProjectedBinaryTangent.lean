import V8Math.ProjectedBinaryGain
import V8Math.ProjectedGainParameter

open Real Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace V8.RealModel
noncomputable section

theorem projected_binary_gain_tangent_eq {a p y w S : ℝ}
    (ha : |a| ≤ 1) (hw : w ∈ Ioo (-1:ℝ) 1) :
    projectedBinaryGainIntegrand a p y w S =
      projectedKernel a p (artanh w) + (S+y-artanh w)*projectedKernelSlope a p (artanh w) := by
  let ψ (t : ℝ) := p+y*(t-a)
  have hψ (t : ℝ) : HasDerivAt ψ y t := by
    have h := (((hasDerivAt_id t).sub_const a).const_mul y).const_add p
    simpa only [ψ, id, mul_one] using h
  have hy : Continuous (fun _ : ℝ => y) := continuous_const
  have ha' : a ∈ Ioo (-(3/2):ℝ) (3/2) :=
    ⟨by linarith only [(abs_le.mp ha).1], by linarith only [(abs_le.mp ha).2]⟩
  have hA := projected_gain_closed_parameter_deriv ha' ⟨hw.1.le,hw.2.le⟩ hy hψ
  have hB := projected_gain_parameter_deriv hy hψ a hw
  have he := hA.unique hB
  have hp : ψ a = p := by simp only [ψ, sub_self, mul_zero, add_zero]
  rw [hp] at he
  rw [projectedBinaryGainIntegrand, he, projected_gain_to_kernel_slope a p hw]
  ring

/-- The tangent bound for the full action interval, including both extreme actions. -/
theorem projected_binary_gain_tangent_le {a p y w S : ℝ} (ha : |a| ≤ 1)
    (hp : p ≤ 0) (hw : w ∈ Icc (-1:ℝ) 1) :
    projectedBinaryGainIntegrand a p y w S ≤ projectedKernel a p (S+y) := by
  have ha' : |a| ≤ 3/2 := ha.trans (by norm_num)
  have hf : ContinuousOn (fun v => projectedBinaryGainIntegrand a p y v S) (Icc (-1:ℝ) 1) :=
    (projected_gain_derivative_continuousOn (ψ := p) (y := y) ha').add
      ((projected_gain_continuousOn (ψ := p) ha').mul continuousOn_const)
  have hi (v : ℝ) (hv : v ∈ Ioo (-1:ℝ) 1) :
      projectedBinaryGainIntegrand a p y v S ≤ projectedKernel a p (S+y) := by
    rw [projected_binary_gain_tangent_eq ha hv]
    exact (projected_kernel_tangent_gap ha hp (artanh v) (S+y)).1
  rw [← closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)] at hf hw
  exact le_on_closure hi hf continuousOn_const hw

/-- The optimal log odds on individual rows lose at most the quadratic tangent remainder. -/
theorem projected_binary_gain_tangent_sq {a p y z S : ℝ} (ha : |a| ≤ 1) (hp : p ≤ 0) :
    projectedKernel a p (S+y) ≤ projectedBinaryGainIntegrand a p y (tanh z) S +
      (32/27)*(S+y-z)^2 := by
  rw [projected_binary_gain_tangent_eq ha ⟨neg_one_lt_tanh z,tanh_lt_one z⟩, artanh_tanh]
  exact (projected_kernel_tangent_gap ha hp z (S+y)).2

end
end V8.RealModel
