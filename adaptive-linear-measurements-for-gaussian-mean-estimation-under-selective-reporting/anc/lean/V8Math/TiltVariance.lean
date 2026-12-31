import V8Math.BandOrigin
import V8Math.SignalSecond
import Mathlib.Probability.Moments.MGFAnalytic

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {p : Measure ℝ} [IsProbabilityMeasure p]

theorem tilted_second_id {t : ℝ}
    (ht : t ∈ interior (integrableExpSet id p)) (a : ℝ) :
    (∫ x, (x-a)^2 * Real.exp (t*x) ∂p) / mgf id p t =
      iteratedDeriv 2 (cgf id p) t + (deriv (cgf id p) t-a)^2 := by
  have hi : Integrable (fun x => Real.exp (t*x)) p := interior_subset ht
  have h1 : Integrable (fun x => x*Real.exp (t*x)) p := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht 1
  have h2 : Integrable (fun x => x^2*Real.exp (t*x)) p :=
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht 2
  have h3 : Integrable (fun x => x^2*Real.exp (t*x)-2*a*(x*Real.exp (t*x))) p :=
    h2.sub (h1.const_mul _)
  have he (x : ℝ) : (x-a)^2 * Real.exp (t*x) =
      x^2*Real.exp (t*x)-2*a*(x*Real.exp (t*x))+a^2*Real.exp (t*x) := by ring
  have hp : 0 < mgf id p t := mgf_pos hi
  simp_rw [he]
  rw [integral_add h3 (hi.const_mul _),integral_sub h2 (h1.const_mul _),
    integral_const_mul,integral_const_mul,iteratedDeriv_two_cgf ht,deriv_cgf ht]
  simp only [id_eq]
  change (_ - 2*a*_+a^2*mgf id p t)/_ = _
  generalize (∫ x, x^2*Real.exp (t*x) ∂p) = A
  generalize (∫ x, x*Real.exp (t*x) ∂p) = B
  field_simp
  ring

theorem tilted_reference (t : ℝ) :
    (∫ x, (x-t)^2 * Real.exp (t*x) ∂standardG) = Real.exp (t^2/2) := by
  have he (x : ℝ) : (x-t)^2 * Real.exp (t*x) =
      Real.exp (t^2/2)*(shiftLikelihood t x*(x-t)^2) := by
    rw [shiftLikelihood,← mul_assoc,← Real.exp_add,add_sub_cancel,mul_comm]
  simp_rw [he]
  rw [integral_const_mul,shiftLikelihood_integral t (f := fun x => (x-t)^2) (by fun_prop)]
  simp [standardG_second]

theorem cgf_upper_of_curvature (h : ∀ t, t ∈ interior (integrableExpSet id p))
    {K : ℝ} (hk : ∀ t, iteratedDeriv 2 (cgf id p) t ≤ K) (t : ℝ) :
    cgf id p t ≤ t*(∫ x, x ∂p)+K*t^2/2 := by
  by_cases ht : 0 = t
  · subst t; simp
  have hu := uniqueDiffOn_uIcc ht
  have hs : uIcc 0 t ⊆ interior (integrableExpSet id p) := fun t _ => h t
  obtain ⟨r,_,hr⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1)
    ht ((analyticOn_cgf.mono hs).contDiffOn hu)
  have hd := (analyticAt_cgf (h 0)).differentiableAt.derivWithin (hu 0 left_mem_uIcc)
  rw [deriv_cgf_zero (h 0),probReal_univ,div_one] at hd
  simp [hd] at hr
  have hm := mul_le_mul_of_nonneg_right (hk r) (sq_nonneg t)
  linarith only [hr,hm]

end
end V8.RealModel
