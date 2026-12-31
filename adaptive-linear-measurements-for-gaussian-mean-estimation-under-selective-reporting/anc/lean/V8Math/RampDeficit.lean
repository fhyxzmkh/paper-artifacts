import V8Math.RampTaylor

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def rampDeficit (d : ℝ) :=
  (d^2-1)*oddGaussianTail d+2*d*phi d-capBiasUnit*d^3*(2/3-d^2/15)

theorem ramp_deficit_derivative (x : ℝ) :
    HasDerivAt rampDeficit (2*x*(oddGaussianTail x-capBiasUnit*x*(1-x^2/6))) x := by
  have hi := hasDerivAt_id' x
  have h₁ := (((hi.pow 2).sub_const 1).mul (dOddGaussianTail x)).add
    ((hi.const_mul 2).mul (dphi x))
  have h₂ := ((hi.pow 3).const_mul capBiasUnit).mul
    (((hi.pow 2).div_const 15).const_sub (2/3))
  convert h₁.sub h₂ using 1
  · rfl
  simp only [Pi.pow_apply]
  ring

theorem ramp_second_bound {d : ℝ} (hd : 0 < d) :
    (∫ z, millRamp d z^2 ∂standardG) ≤ millQ d := by
  have h := ramp_monotone ramp_deficit_derivative (fun _ hx =>
    mul_nonneg (by positivity) (sub_nonneg.mpr (oddGaussianTail_bounds hx).1)) hd.le
  simp only [rampDeficit,oddGaussianTail_zero,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,
    zero_mul,add_zero,sub_zero] at h
  rw [oddGaussianTail,standardG_tail_symmetry] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  rw [ramp_second hd,millQ]
  linarith only [h]

theorem millJ_range {d : ℝ} (hd : d ∈ Ioc (0:ℝ) 0.021) :
    millJ d ∈ Icc (0.9999:ℝ) 1 := by
  have h₁ := hd.1
  have h₂ := hd.2
  have h₃ : d^2 ≤ 0.000441 := by nlinarith
  have h₄ : d^4 ≤ 0.000441*d^2 := by nlinarith [mul_le_mul_of_nonneg_right h₃ (sq_nonneg d)]
  have h₆ : d^6 ≤ 0.000441*d^4 := by nlinarith [mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ d^4)]
  unfold millJ
  constructor <;> nlinarith [show 0 ≤ d^6 by positivity,show 0 ≤ d^4 by positivity]

theorem mill_shift_range {d ε : ℝ} (hd : d ∈ Ioc (0:ℝ) 0.021) (he : 0 < ε) :
    0 < capBiasUnit*ε*millJ d ∧
    ε*millBeta d ∈ Icc (capBiasUnit*ε*millJ d) (capBiasUnit*ε) := by
  have hb := biasUnit_pos
  have hj : 0 < millJ d := by linarith [(millJ_range hd).1]
  obtain ⟨l,u⟩ := ramp_beta_bounds hd.1
  exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_left l he.le],
    by nlinarith [mul_le_mul_of_nonneg_left u he.le]⟩

end
end V8.RealModel
