import V8Math.MillRamp

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem ramp_integral {d : ℝ} (hd : 0 < d) {f g : ℝ → ℝ}
    (he : ∀ x, f (-x) = f x) (hm : ∀ x, |x| ≤ d → f x = x^2)
    (ht : ∀ x, d < x → f x = x^2-g x)
    (mg : Measurable g) (ig : Integrable g standardG) :
    (∫ z, f z ∂standardG) = 1-2*(∫ z in Ioi d, g z ∂standardG) := by
  let t := (Ioi d).indicator g
  have it : Integrable t standardG := ig.indicator measurableSet_Ioi
  have mt : Measurable t := mg.indicator measurableSet_Ioi
  have hn : MeasurePreserving (fun z : ℝ => -z) standardG standardG := standardG_neg_preserve
  have ino : Integrable (fun z => t (-z)) standardG := hn.integrable_comp_of_integrable it
  have hf : f = fun z => z^2 - t z - t (-z) := by
    ext z
    by_cases hp : d < z
    · rw [ht z hp]
      simp [t,hp,show ¬d < -z by linarith]
    by_cases hl : d < -z
    · rw [← he z,ht _ hl,neg_sq]
      simp [t,hp,hl]
    rw [hm z (abs_le.mpr ⟨by linarith,by linarith⟩)]
    simp [t,hp,hl]
  have ht₂ : Integrable (fun z => z^2 - t z) standardG := standardG_memLp.integrable_sq.sub it
  rw [hf,integral_sub ht₂ ino,
    integral_sub standardG_memLp.integrable_sq it,standardG_second,
    ← preserved_integral hn mt]
  unfold t
  rw [integral_indicator measurableSet_Ioi]
  ring

theorem ramp_first {d : ℝ} (hd : 0 < d) :
    d * millBeta d = oddGaussianTail d := by
  have hi : Integrable (fun x => d*x) standardG :=
    (standardG_memLp.integrable (by norm_num)).const_mul _
  have h := ramp_integral hd (f := fun z => d*(z*millRamp d z))
    (fun x => by rw [millRamp_odd];ring)
    (fun x hx => by rw [millRamp_mid hd hx];field_simp)
    (fun x hx => by rw [millRamp_high hd hx.le,Pi.sub_apply];ring)
    (by fun_prop) (standardG_memLp.integrable_sq.sub hi)
  simp only [Pi.sub_apply] at h
  rw [integral_const_mul,integral_sub standardG_memLp.integrable_sq.integrableOn hi.integrableOn,
    integral_const_mul,standard_upper_first,standard_upper_second] at h
  rw [millBeta,h,oddGaussianTail,standardG_tail_symmetry]
  ring

theorem ramp_second {d : ℝ} (hd : 0 < d) :
    d^2 * (∫ z, millRamp d z^2 ∂standardG) = 1-2*(Q d+d*phi d-d^2*Q d) := by
  have h := ramp_integral hd (f := fun z => d^2*millRamp d z^2)
    (fun x => by rw [millRamp_odd,neg_sq])
    (fun x hx => by rw [millRamp_mid hd hx];field_simp)
    (fun x hx => by rw [millRamp_high hd hx.le,Pi.sub_apply];ring)
    (by fun_prop) (standardG_memLp.integrable_sq.sub (integrable_const (d^2)))
  simp only [Pi.sub_apply] at h
  rw [integral_const_mul,integral_sub standardG_memLp.integrable_sq.integrableOn
    (integrable_const _),setIntegral_const,smul_eq_mul,real_tail,sub_zero,standard_upper_second] at h
  rw [h,mul_comm (Q d)]

end
end V8.RealModel
