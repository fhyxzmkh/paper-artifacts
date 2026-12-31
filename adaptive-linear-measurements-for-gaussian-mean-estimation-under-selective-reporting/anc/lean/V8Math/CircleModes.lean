import V8Math.LikelihoodBound

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped ComplexConjugate

def fullAngle : Measure ℝ := volume.restrict (Icc 0 (2*π))

theorem fullAngle_const (c : ℝ) : (∫ _θ, c ∂fullAngle) = 2*π*c := by
  rw [fullAngle,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem fullAngle_complex_const (c : ℂ) : (∫ _θ, c ∂fullAngle) = (2*π:ℂ)*c := by
  rw [fullAngle,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_const,sub_zero,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]

theorem phase_pair (j k : ℕ) (θ : ℝ) :
    conj (phaseVector θ ^ j) * phaseVector θ ^ k =
      Complex.exp (((k:ℂ)-j)*Complex.I*(θ:ℂ)) := by
  simp only [phaseVector,← Complex.exp_natCast_mul,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I,map_natCast,← Complex.exp_add]
  congr 1
  ring

theorem phase_pair_integral (j k : ℕ) :
    (∫ θ, conj (phaseVector θ ^ j) * phaseVector θ ^ k ∂fullAngle) =
      if j=k then (2*π:ℂ) else 0 := by
  simp_rw [phase_pair]
  by_cases h : j=k
  · subst k
    simp only [sub_self,zero_mul,Complex.exp_zero,fullAngle_complex_const,mul_one,ite_true]
  have hc : ((k:ℂ)-j)*Complex.I ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)) Complex.I_ne_zero
  rw [fullAngle,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by positivity),
    integral_exp_mul_complex hc,Complex.ofReal_zero,mul_zero,Complex.exp_zero,ite_eq_right h]
  have he : ((k:ℂ)-j)*Complex.I*((2*π:ℝ):ℂ) = (((k:ℤ)-j:ℤ):ℂ)*(2*π*Complex.I) := by
    push_cast
    ring
  rw [he,Complex.exp_int_mul_two_pi_mul_I,sub_self,zero_div]

theorem planePoint_pair_integral (r : ℝ) (j k : ℕ) :
    (∫ θ, conj (planePoint r θ ^ j)*planePoint r θ ^ k ∂fullAngle) =
      if j=k then (2*π:ℂ)*(r:ℂ)^(2*j) else 0 := by
  have he (θ : ℝ) : conj (planePoint r θ ^ j)*planePoint r θ ^ k =
      (r:ℂ)^j*(r:ℂ)^k*(conj (phaseVector θ^j)*phaseVector θ^k) := by
    simp only [planePoint,mul_pow,map_mul,map_pow,Complex.conj_ofReal]
    ring
  simp_rw [he]
  rw [integral_const_mul,phase_pair_integral]
  by_cases h : j=k
  · subst k
    rw [ite_eq_left rfl,ite_eq_left rfl,two_mul j,pow_add,mul_comm]
  · rw [ite_eq_right h,ite_eq_right h,mul_zero]

end
end V8.RealModel
