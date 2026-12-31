import V8Math.RampIntegral

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem ramp_monotone {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, 0 ≤ x → 0 ≤ g x) {d : ℝ} (hd : 0 ≤ d) : f 0 ≤ f d := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
    (fun x _ => (h x).continuousAt.continuousWithinAt)
    (fun x _ => (h x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(h x).deriv];exact hg x (interior_subset hx))
  exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hd) hd

theorem ramp_exp_quadratic {x : ℝ} (hx : 0 ≤ x) :
    exp (-x) ≤ 1-x+x^2/2 := by
  have hd (x : ℝ) : HasDerivAt (fun t => 1-t+t^2/2-exp (-t)) (-1+x+exp (-x)) x := by
    convert (((hasDerivAt_id' x).const_sub 1).add (((hasDerivAt_id' x).pow 2).div_const 2)).sub
      (hasDerivAt_id' x).neg.exp using 1
    simp only [Pi.neg_apply]
    ring
  have h := ramp_monotone hd (fun t _ => by linarith [Real.add_one_le_exp (-t)]) hx
  norm_num at h
  linarith

theorem ramp_exp_cubic {x : ℝ} (hx : 0 ≤ x) :
    1-x+x^2/2-x^3/6 ≤ exp (-x) := by
  have hd (x : ℝ) : HasDerivAt (fun t => exp (-t)-(1-t+t^2/2-t^3/6))
      (1-x+x^2/2-exp (-x)) x := by
    convert (hasDerivAt_id' x).neg.exp.sub ((((hasDerivAt_id' x).const_sub 1).add
      (((hasDerivAt_id' x).pow 2).div_const 2)).sub (((hasDerivAt_id' x).pow 3).div_const 6)) using 1
    simp only [Pi.neg_apply]
    ring
  have h := ramp_monotone hd (fun _ ht => sub_nonneg.mpr (ramp_exp_quadratic ht)) hx
  norm_num at h
  linarith

theorem ramp_beta_bounds {d : ℝ} (hd : 0 < d) :
    capBiasUnit * millJ d ≤ millBeta d ∧ millBeta d ≤ capBiasUnit := by
  have he (x : ℝ) : HasDerivAt (fun y => oddGaussianTail y-capBiasUnit*millJ y*y)
      (capBiasUnit*(exp (-(x^2/2))-(1-x^2/2+(x^2/2)^2/2-(x^2/2)^3/6))) x := by
    have hi := hasDerivAt_id' x
    have hj := (((((hi.pow 2).div_const 6).const_sub 1).add ((hi.pow 4).div_const 40)).sub
      ((hi.pow 6).div_const 336)).const_mul capBiasUnit
    convert (oddGaussianTail_deriv x).sub (hj.mul hi) using 1
    · rfl
    simp only [Pi.pow_apply,Pi.sub_apply,Pi.add_apply,neg_div]
    ring
  have h := ramp_monotone he (fun x _ => mul_nonneg biasUnit_pos.le
    (sub_nonneg.mpr (ramp_exp_cubic (by positivity)))) hd.le
  rw [oddGaussianTail_zero,mul_zero,sub_zero,← ramp_first hd] at h
  have h' := (oddGaussianTail_bounds hd.le).2
  rw [← ramp_first hd] at h'
  exact ⟨le_of_mul_le_mul_left (by linarith) hd,le_of_mul_le_mul_left (by linarith) hd⟩

end
end V8.RealModel
