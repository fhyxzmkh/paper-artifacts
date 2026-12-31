import V8Math.GaussianParts

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

/-- A one-sided version of Gaussian integration by parts, with the value at the
    finite boundary retained. The boundary at infinity follows from L1 bounds. -/
theorem gaussian_upper_parts {f g : ℝ → ℝ} (hf : Integrable f standardG)
    (hg : Integrable g standardG) (hd : ∀ x, HasDerivAt f (x*f x+g x) x) (a : ℝ) :
    (∫ x in Ioi a, g x ∂standardG) = -(f a * phi a) := by
  have h (x : ℝ) : HasDerivAt (fun z => f z * phi z) (g x * phi x) x := by
    convert (hd x).mul (dphi x) using 1
    ring
  have hi := (gaussian_integrable_density hg).integrableOn (s := Ioi a)
  have hl := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x _ => h x) hi
    (gaussian_integrable_density hf).integrableOn
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => h x) hi hl
  rw [← integral_indicator measurableSet_Ioi,
    integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  have he (x : ℝ) : gaussianPDFReal 0 1 x • (Ioi a).indicator g x =
      (Ioi a).indicator (fun t => g t*phi t) x := by
    by_cases hx : x ∈ Ioi a <;> simp [hx,phi,smul_eq_mul,mul_comm]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi,hh,zero_sub]

theorem standard_upper_first (a : ℝ) : (∫ x in Ioi a, x ∂standardG) = phi a := by
  have h := gaussian_upper_parts (f := fun _ => -1) (integrable_const _)
    (standardG_memLp.integrable (by norm_num)) (fun x => by
      simpa using hasDerivAt_const x (-1:ℝ)) a
  simpa using h

theorem standard_upper_second (a : ℝ) :
    (∫ x in Ioi a, x^2 ∂standardG) = Q a + a*phi a := by
  have hi := standardG_memLp.integrable_sq
  have hj := standardG_memLp.integrable (by norm_num)
  have h := gaussian_upper_parts hj.neg ((hi).sub (integrable_const 1)) (fun x => by
    convert (hasDerivAt_id' x).neg using 1
    simp
    ring) a
  simp only [Pi.sub_apply,Pi.neg_apply] at h
  rw [integral_sub hi.integrableOn (integrable_const 1),setIntegral_const,
    smul_eq_mul,mul_one,real_tail,sub_zero] at h
  linarith

end
end V8.RealModel
