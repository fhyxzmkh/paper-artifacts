import V8Math.DecayPower
import V8Math.DecayShift

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {f g : ℝ → ℝ} {C : ℝ}

theorem DecayDerivative.moment (h : DecayDerivative f g) (hf : DecayBound C f) :
    PathField 0 (fun t x => x*f (x+t)) (fun x => x*g x) volume := by
  obtain ⟨K,hK⟩ := h.decay
  have hl : DecayBound (K*exp 1) (fun x => K*exp 1*exp (-|x|)) :=
    fun x => (abs_of_nonneg (mul_nonneg (mul_nonneg hK.nonneg (exp_pos _).le) (exp_pos _).le)).le
  have hi := (hl.x_int (by fun_prop)).abs
  refine path_extend (fun t => measurable_id.mul (h.cont.measurable.comp (measurable_id.add_const _)))
    (measurable_id.mul h.meas) ?_ ?_ hi ?_
  · filter_upwards [h.full] with x hx
    have he : HasDerivAt f (g x) (x+0) := by simpa
    simpa only [Function.comp_def,mul_one] using! (he.comp 0
      ((hasDerivAt_id' (0:ℝ)).const_add x)).const_mul x
  · simpa only [add_zero] using hf.x_int h.cont.measurable
  intro x t ht u hu
  have hh (v : ℝ) (hv : v ∈ pathNear 0) : |x+v-x| ≤ 1 := by
    rw [add_sub_cancel_left,abs_le]
    constructor <;> linarith [hv.1,hv.2]
  have he := h.lip hK (hh t ht) (hh u hu)
  rw [add_sub_add_left_eq_sub] at he
  rw [← mul_sub,abs_mul,abs_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact he.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))

theorem DecayDerivative.parts (h : DecayDerivative f g) (hf : DecayBound C f) :
    (∫ x, x*g x) = -(∫ x, f x) := by
  have hd := (h.moment hf).integral.2
  have he (t : ℝ) : (∫ x, x*f (x+t)) = (∫ x, x*f x) - t*(∫ x, f x) := by
    rw [← integral_const_mul,← integral_sub (hf.x_int h.cont.measurable)
      ((hf.int h.cont.measurable).const_mul t),
      ← integral_add_right_eq_self (fun x => x*f x-t*f x) t]
    simp_rw [← sub_mul,add_sub_cancel_right]
  simp_rw [he] at hd
  have hs := ((hasDerivAt_id' (0:ℝ)).mul_const (∫ x, f x)).const_sub (∫ x, x*f x)
  simpa only [one_mul] using hd.unique hs

end
end V8.RealModel
