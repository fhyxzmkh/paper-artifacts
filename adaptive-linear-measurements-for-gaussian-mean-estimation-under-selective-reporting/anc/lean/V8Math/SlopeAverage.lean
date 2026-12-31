import V8Math.CapInfo

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem slope_half_integral (f : ℝ → ℝ) :
    (∫ x, tailSlope x * f x ∂standardG) = halfUnit * ∫ x, f (halfNoise*x) ∂standardG := by
  have hp := halfNoise_pos
  have he (x : ℝ) : phi (halfNoise*x)*(tailSlope (halfNoise*x)*f (halfNoise*x)) =
      capBiasUnit * (phi x*f (halfNoise*x)) := by
    rw [tailSlope_eq,phi_eq,phi_eq]
    have h : Real.exp (-(halfNoise*x)^2/2)*Real.exp (-(halfNoise*x)^2/2) =
        Real.exp (-x^2/2) := by
      rw [← Real.exp_add,mul_pow,halfNoise_square]
      congr 1
      ring
    rw [← h]
    ring
  have hi := Measure.integral_comp_mul_left (fun y => phi y*(tailSlope y*f y)) halfNoise
  simp_rw [he] at hi
  rw [integral_const_mul,smul_eq_mul,abs_of_pos (inv_pos.mpr hp)] at hi
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  change (∫ x, phi x*(tailSlope x*f x)) = halfUnit * ∫ x, phi x*f (halfNoise*x)
  rw [halfUnit,mul_comm capBiasUnit,mul_assoc,hi,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

theorem tailSlope_mean : (∫ x, tailSlope x ∂standardG) = halfUnit := by
  simpa using slope_half_integral (fun _ => 1)

theorem halfOdd_second :
    (∫ x, oddGaussianTail (halfNoise*x)^2 ∂standardG) = 2/π*Real.arcsin (1/3) := by
  have he (x : ℝ) : oddGaussianTail (halfNoise*x) = smoothSign 0 (sumCorr 3) x := by
    rw [smoothSign,sumCorr_arg (by norm_num),show (3:ℝ)-1=2 by norm_num]
    congr 1
    rw [halfNoise,Real.sqrt_div zero_le_one,Real.sqrt_one]
    ring
  simp_rw [he]
  rw [smoothSign_arc (sumCorr_small (by norm_num)),sumCorr_sq (by norm_num)]

theorem oddGaussianTail_cube_first :
    (∫ x, x*oddGaussianTail x^3 ∂standardG) = 3*halfUnit*(2/π)*Real.arcsin (1/3) := by
  have hb : UniformBound oddGaussianTail := ⟨1,zero_le_one,oddGaussianTail_bound⟩
  have hc : UniformBound (fun x => oddGaussianTail x ^ 3) := by
    simp only [pow_succ _ 2]; exact hb.sq.mul hb
  have hm := oddGaussianTail_meas.pow_const (3:ℕ)
  have hn := oddGaussianTail_meas.pow_const (2:ℕ)
  have hi := hc.mul_integrable hm (standardG_memLp.integrable (by norm_num))
  have hj := hb.sq.mul_integrable hn (tailSlope_lp.integrable (by norm_num))
  have hh := gaussian_stein (hc.integrable hm) (hj.const_mul (3:ℝ)) hi (fun x => by
    have hd : HasDerivAt oddGaussianTail (tailSlope x) x := dOddGaussianTail _
    convert hd.pow 3 using 1
    norm_num
    ring)
  rw [hh,integral_const_mul,slope_half_integral (fun x => oddGaussianTail x ^ 2),halfOdd_second]
  ring

end
end V8.RealModel
