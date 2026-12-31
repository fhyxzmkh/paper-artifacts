import V8Math.ShapeDelta

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem absolute_dilation {q : ℝ} (hq : 0 < q) :
    (∫ x, |x| * Real.exp ((1-q)*x^2/2) ∂standardG) = capBiasUnit/q := by
  have hp := Real.sqrt_pos.mpr hq
  have hi := Measure.integral_comp_mul_left (fun y => phi y*|y|) (√q)
  have he (x : ℝ) : phi (√q*x)*|√q*x| =
      √q * (phi x*(|x| * Real.exp ((1-q)*x^2/2))) := by
    rw [phi_eq,phi_eq,abs_mul,abs_of_pos hp,mul_pow,Real.sq_sqrt hq.le]
    have h : Real.exp (-(q*x^2)/2) =
        Real.exp (-x^2/2) * Real.exp ((1-q)*x^2/2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h]
    ring
  simp_rw [he] at hi
  have hb := standardG_abs
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)] at hb ⊢
  change (∫ x, phi x * |x|) = _ at hb
  rw [integral_const_mul,hb,abs_of_pos (inv_pos.mpr hp),smul_eq_mul] at hi
  change (∫ x, phi x * (|x| * Real.exp ((1-q)*x^2/2))) = _
  rw [← mul_left_cancel_iff_of_pos hp,hi]
  field_simp
  rw [Real.sq_sqrt hq.le,mul_comm]

theorem absolute_slope (t : ℝ) :
    (∫ x, |x| * tailSlope (t*|x|) ∂standardG) = (2/π)*(1/(1+t^2)) := by
  have he (x : ℝ) : |x| * tailSlope (t*|x|) =
      capBiasUnit*(|x| * Real.exp ((1-(1+t^2))*x^2/2)) := by
    rw [tailSlope_eq,mul_pow,sq_abs,mul_left_comm,show 1-(1+t^2) = -t^2 by ring,neg_mul]
  simp_rw [he]
  rw [integral_const_mul,absolute_dilation (by positivity)]
  have hb : capBiasUnit^2 = 2/π := Real.sq_sqrt (by positivity)
  rw [← hb]
  ring

theorem absolute_sign_deriv (t : ℝ) :
    HasDerivAt (fun t => ∫ x, oddGaussianTail (t*|x|) ∂standardG) ((2/π)*(1/(1+t^2))) t := by
  let F := fun t x : ℝ => oddGaussianTail (t*|x|)
  let G := fun t x : ℝ => |x| * tailSlope (t*|x|)
  have hF : ParamControl standardG F :=
    ⟨_,integrable_const 1,fun _ _ => oddGaussianTail_bound _⟩
  have hG : ParamControl standardG G := by
    refine ⟨_,std_fourLp.integrable.abs,fun t x => ?_⟩
    unfold G
    rw [abs_mul,abs_abs,abs_of_nonneg (tailSlope_nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((tailSlope_bound _).trans biasUnit_bounds.2.2.2)
  have hm (t : ℝ) : Measurable (F t) :=
    oddGaussianTail_meas.comp (continuous_abs.measurable.const_mul _)
  have hn (t : ℝ) : Measurable (G t) :=
    continuous_abs.measurable.mul (tailSlope_meas.comp (continuous_abs.measurable.const_mul _))
  have hd (t x : ℝ) : HasDerivAt (fun s => F s x) (G t x) t := by
    have h : HasDerivAt oddGaussianTail (tailSlope (t*|x|)) (t*|x|) := dOddGaussianTail _
    unfold G
    rw [mul_comm |x|]
    simpa only [one_mul,Function.comp_def,F] using h.comp t ((hasDerivAt_id' t).mul_const |x|)
  rw [← absolute_slope]
  exact controlled_deriv hF hG hm hn hd t

theorem absolute_sign_mean (t : ℝ) :
    (∫ x, oddGaussianTail (t*|x|) ∂standardG) = (2/π)*Real.arctan t := by
  have hc : Continuous (fun r : ℝ => (2/π)*(1/(1+r^2))) := by
    have hn (x : ℝ) : 1+x^2 ≠ 0 := by positivity
    have hd : Continuous (fun x : ℝ => 1+x^2) := by fun_prop
    exact (continuous_const (y := 2/π)).mul ((continuous_const (y := (1:ℝ))).div hd hn)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => ∫ x, oddGaussianTail (r*|x|) ∂standardG)
    (f' := fun r => (2/π)*(1/(1+r^2))) (fun r _ => absolute_sign_deriv r)
    (hc.intervalIntegrable 0 t)
  have hj := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => (2/π)*Real.arctan r) (f' := fun r => (2/π)*(1/(1+r^2)))
    (fun r _ => (Real.hasDerivAt_arctan r).const_mul _) (hc.intervalIntegrable 0 t)
  simpa [oddGaussianTail_zero] using hi.symm.trans hj

end
end V8.RealModel
