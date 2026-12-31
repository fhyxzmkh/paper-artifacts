import V8Math.PairScoreVariance

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped ComplexConjugate

theorem complex_exp_moment (z : ℂ) :
    (∫ x, Complex.exp (z * (x:ℂ)) ∂standardG) = Complex.exp (z^2/2) := by
  simpa [complexMGF] using complexMGF_id_gaussianReal (μ := 0) (v := 1) z

def complexStd (r : ℝ × ℝ) : ℂ := (halfNoise:ℂ)*((r.1:ℂ)+Complex.I*r.2)

theorem complexStd_meas : Measurable complexStd := by unfold complexStd; fun_prop

def complexG : Measure ℂ := (standardG.prod standardG).map complexStd

instance complexG_prob : IsProbabilityMeasure complexG :=
  (Measure.isProbabilityMeasure_map_iff complexStd_meas.aemeasurable).mpr inferInstance

theorem halfNoiseC_square : (halfNoise:ℂ)^2 = 1/2 := by
  rw [← Complex.ofReal_pow,halfNoise_square]
  norm_num

/-- The complex Gaussian has independent coordinates of variance one half.
    Its two-variable exponential transform is exp(s*t). -/
theorem complexG_transform (s t : ℂ) :
    (∫ z, Complex.exp (s*z+t*conj z) ∂complexG) = Complex.exp (s*t) := by
  let a := (s+t)*halfNoise
  let b := (s-t)*halfNoise*Complex.I
  have e (r : ℝ × ℝ) : Complex.exp (s*complexStd r+t*conj (complexStd r)) =
      Complex.exp (a*r.1) * Complex.exp (b*r.2) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [complexStd,map_mul,map_add,Complex.conj_ofReal,Complex.conj_I]
    unfold a b
    ring
  rw [complexG,integral_map complexStd_meas.aemeasurable (by fun_prop)]
  simp_rw [e]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp (a*x)) (fun y : ℝ => Complex.exp (b*y)),
    complex_exp_moment,complex_exp_moment,← Complex.exp_add]
  congr 1
  unfold a b
  rw [mul_pow,mul_pow,mul_pow,Complex.I_sq,halfNoiseC_square]
  ring

theorem complexG_pair (s t : ℝ) :
    (∫ z, inner ℂ (Complex.exp (s*z)) (Complex.exp (t*z)) ∂complexG) =
      (Real.exp (s*t):ℂ) := by
  simp only [RCLike.inner_apply,← Complex.exp_conj,map_mul,Complex.conj_ofReal,← Complex.exp_add]
  rw [complexG_transform,Complex.ofReal_exp,Complex.ofReal_mul,mul_comm]

theorem complexG_lp (t : ℝ) :
    MemLp (fun z : ℂ => Complex.exp (t*z)) 2 complexG := by
  have hi : Integrable (fun z : ℂ => inner ℂ (Complex.exp (t*z)) (Complex.exp (t*z))) complexG := by
    by_contra hh
    have he := complexG_pair t t
    rw [integral_undef hh] at he
    exact (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') he.symm
  have he (z : ℂ) : ‖inner ℂ (Complex.exp (t*z)) (Complex.exp (t*z))‖ =
      ‖Complex.exp (t*z)‖^2 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  apply (memLp_norm_iff (by fun_prop : AEStronglyMeasurable
    (fun z : ℂ => Complex.exp (t*z)) complexG)).mp
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  simpa only [he] using hi.norm

end
end V8.RealModel
