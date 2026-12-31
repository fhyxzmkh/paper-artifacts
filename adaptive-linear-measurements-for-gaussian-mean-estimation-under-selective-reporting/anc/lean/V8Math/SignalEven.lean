import V8Math.SignalCross

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem signalEven_lp (t : ℝ) : MemLp (signalEven t) 2 standardG := by
  have he : signalEven t = fun y => (signalExcess t y + signalExcess (-t) y)*2⁻¹ := by
    funext y
    simp only [signalEven,signalExcess,signalLikelihood_neg,div_eq_mul_inv]
  rw [he]
  exact ((signalExcess_lp t).add (signalExcess_lp (-t))).mul_const _

theorem signalExcess_cross {t : ℝ} (ht : 0 < t) (he : t ≤ 1) :
    let u := t*capBiasUnit
    (∫ y, signalExcess t y * signalExcess (-t) y ∂standardG) =
      Real.exp (-u^2) * (1-t^2 + 2*(t+t^2)*oddGaussianTail u) - 1 := by
  have h₁ := signalLikelihood_lp t
  have h₂ := signalLikelihood_lp (-t)
  have ia := h₁.integrable (by norm_num)
  have ib := h₂.integrable (by norm_num)
  have iP : Integrable (fun y => signalLikelihood t y*signalLikelihood (-t) y) standardG :=
    h₁.integrable_mul h₂
  have isub : Integrable (fun y => signalLikelihood (-t) y - 1) standardG :=
    ib.sub (integrable_const 1)
  have hi : Integrable (fun y => signalLikelihood t y+(signalLikelihood (-t) y - 1)) standardG :=
    ia.add isub
  have e (y : ℝ) : signalExcess t y*signalExcess (-t) y =
      signalLikelihood t y * signalLikelihood (-t) y -
        (signalLikelihood t y + (signalLikelihood (-t) y - 1)) := by
    unfold signalExcess
    ring
  have hp : |t| ≤ 1 := by rw [abs_of_pos ht]; exact he
  have hn : |-t| ≤ 1 := by rw [abs_neg]; exact hp
  simp_rw [e]
  rw [integral_sub iP hi,integral_add ia isub,integral_sub ib (integrable_const _),
    signalLikelihood_mass hp,signalLikelihood_mass hn,
    integral_const,probReal_univ,one_smul,signalLikelihood_cross ht]
  ring

theorem signalEven_energy {t : ℝ} (ht : |t| ≤ 1) :
    (∫ y, signalEven t y ^2 ∂standardG) =
      ((∫ y, signalExcess t y ^2 ∂standardG) +
        (∫ y, signalExcess t y * signalExcess (-t) y ∂standardG))/2 := by
  have h₁ := signalExcess_lp t
  have h₂ := signalExcess_lp (-t)
  have ih : Integrable (fun y => signalExcess t y ^2 + signalExcess (-t) y ^2) standardG :=
    h₁.integrable_sq.add h₂.integrable_sq
  have ic : Integrable (fun y => signalExcess t y*signalExcess (-t) y) standardG :=
    h₁.integrable_mul h₂
  have e (y : ℝ) : signalEven t y^2 =
      ((signalExcess t y^2+signalExcess (-t) y^2)+2*(signalExcess t y*signalExcess (-t) y))/4 := by
    simp only [signalEven,signalExcess,signalLikelihood_neg]
    ring
  have eq : (∫ y, signalExcess (-t) y^2 ∂standardG) = ∫ y, signalExcess t y^2 ∂standardG := by
    rw [signalExcess_second (show |-t| ≤ 1 by rwa [abs_neg]),signalExcess_second ht,neg_mul,
      oddGaussianTail_odd,neg_sq,neg_sq]
    ring
  simp_rw [e]
  rw [integral_div,integral_add ih (ic.const_mul _),integral_add h₁.integrable_sq h₂.integrable_sq,
    integral_const_mul,eq]
  ring

theorem signalEven_second {t : ℝ} (ht : 0 < t) (he : t ≤ 1) :
    let u := t*capBiasUnit
    let d := u^2
    (∫ y, signalEven t y^2 ∂standardG) =
      Real.cosh d-1+t^2*Real.sinh d-2*t*oddGaussianTail u*Real.sinh d+
        t^2*oddGaussianTail u*Real.exp (-d) := by
  have hp : |t| ≤ 1 := by rw [abs_of_pos ht]; exact he
  rw [signalEven_energy hp,signalExcess_second hp,signalExcess_cross ht he]
  simp only [Real.cosh_eq,Real.sinh_eq]
  ring

end
end V8.RealModel
