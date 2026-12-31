import V8Math.DecayPower

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 120000
namespace V8.RealModel
noncomputable section

theorem decay_identity {f g q : ℝ → ℝ} {r : ℝ} (hf : Integrable f)
    (hg : Integrable g) (hq : Integrable q)
    (hd : ∀ x, HasDerivAt f (r*g x-q x) x) :
    r*(∫ x, g x) = ∫ x, q x := by
  have hi : Integrable (fun x => r*g x-q x) := (hg.const_mul r).sub hq
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd hi hf
  rw [integral_sub (hg.const_mul r) hq,integral_const_mul] at h
  exact sub_eq_zero.mp h

theorem decay_parts {f g : ℝ → ℝ} {C K : ℝ} (hf : DecayBound C f) (hg : DecayBound K g)
    (mf : Measurable f) (mg : Measurable g)
    (hd : ∀ x, HasDerivAt f (-g x) x) (n : ℕ) :
    (n+1:ℝ)*(∫ x, x^n*f x) = ∫ x, x^(n+1)*g x := by
  have H (x : ℝ) : HasDerivAt (fun y => y^(n+1)*f y)
      ((n+1:ℝ)*(x^n*f x) - x^(n+1)*g x) x := by
    have hh := ((hasDerivAt_id' x).pow (n+1)).mul (hd x)
    simpa only [Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
      mul_one,mul_neg,sub_eq_add_neg,mul_assoc] using! hh
  exact decay_identity (hf.pow_int mf (n+1)) (hf.pow_int mf n) (hg.pow_int mg (n+1)) H

end
end V8.RealModel
