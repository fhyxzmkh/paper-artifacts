import V8Math.SignalSecond

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem crossing_sign_product (y : ℝ) {u : ℝ} (hu : 0 < u) :
    signStep (y-u)*signStep (u+y) = 1 - signStep (u+y) + signStep (y-u) := by
  by_cases h : 0 < u+y
  · rw [show signStep (u+y) = 1 by simp [signStep,h]]
    ring
  · have h' : y-u < 0 := by linarith
    rw [show signStep (y-u) = -1 by simp [signStep,h',not_lt.mpr h'.le]]
    ring

theorem signalLikelihood_cross_identity {t : ℝ} (ht : 0 < t) (y : ℝ) :
    let u := t*capBiasUnit
    signalLikelihood t y * signalLikelihood (-t) y =
      Real.exp (-u^2) * (1-t^2 + (t+t^2)*(signStep (u+y)-signStep (-u+y))) := by
  let u := t*capBiasUnit
  have hu : 0 < u := mul_pos ht biasUnit_pos
  have h : shiftLikelihood u y * shiftLikelihood (-u) y = Real.exp (-u^2) := by
    rw [shiftLikelihood,shiftLikelihood,← Real.exp_add]
    congr 1
    ring
  dsimp only
  rw [signalLikelihood,signalLikelihood,neg_mul,mul_mul_mul_comm,h]
  change _ * (signWeight t (y-u) * signWeight (-t) (y- -u)) = _
  rw [sub_neg_eq_add,add_comm y u,signWeight,signWeight]
  have e : -u+y = y-u := by ring
  rw [show -(t*capBiasUnit)+y = y-u from e]
  congr 1
  linear_combination -(t^2)*crossing_sign_product y hu

theorem signalLikelihood_cross {t : ℝ} (ht : 0 < t) :
    let u := t*capBiasUnit
    (∫ y, signalLikelihood t y * signalLikelihood (-t) y ∂standardG) =
      Real.exp (-u^2) * (1-t^2 + 2*(t+t^2)*oddGaussianTail u) := by
  let u := t*capBiasUnit
  have hi : Integrable (fun y => signStep (u+y) - signStep (-u+y)) standardG :=
    (normal_sign_int u).sub (normal_sign_int _)
  dsimp only
  simp_rw [signalLikelihood_cross_identity ht]
  change (∫ y, Real.exp (-u^2)*(1-t^2+(t+t^2)*(signStep (u+y)-signStep (-u+y))) ∂standardG) =
    Real.exp (-u^2)*(1-t^2+2*(t+t^2)*oddGaussianTail u)
  rw [integral_const_mul,integral_add (integrable_const _) (hi.const_mul _),
    integral_const_mul,integral_sub (normal_sign_int u) (normal_sign_int (-u)),
    normal_sign_mean,normal_sign_mean,oddGaussianTail_odd,
    integral_const,probReal_univ,one_smul]
  ring

def signalExcess (t y : ℝ) := signalLikelihood t y - 1

def signalEven (t y : ℝ) := (signalExcess t y + signalExcess t (-y))/2

theorem signalLikelihood_neg (t y : ℝ) : signalLikelihood t (-y) = signalLikelihood (-t) y := by
  unfold signalLikelihood shiftLikelihood signWeight
  rw [show -y - t*capBiasUnit = -(y - -t*capBiasUnit) by ring,signStep_odd,
    neg_mul,neg_sq]
  simp only [neg_mul,mul_neg]

theorem signalExcess_lp (t : ℝ) : MemLp (signalExcess t) 2 standardG :=
  (signalLikelihood_lp t).sub (memLp_const 1)

theorem signalExcess_second {t : ℝ} (ht : |t| ≤ 1) :
    (∫ y, signalExcess t y ^ 2 ∂standardG) =
      Real.exp ((t*capBiasUnit)^2)*(1+t^2-2*t*oddGaussianTail (t*capBiasUnit)) - 1 := by
  have hi := signalLikelihood_lp t
  have h := hi.integrable (by norm_num)
  have e (y) : signalExcess t y^2 = signalLikelihood t y^2 - (2*signalLikelihood t y - 1) := by
    unfold signalExcess
    ring
  have hs : Integrable (fun y => 2*signalLikelihood t y - 1) standardG :=
    (h.const_mul 2).sub (integrable_const 1)
  simp_rw [e]
  rw [integral_sub hi.integrable_sq hs,integral_sub (h.const_mul _) (integrable_const _),
    integral_const_mul,signalLikelihood_mass ht,signalLikelihood_second,
    integral_const,probReal_univ,one_smul]
  ring

end
end V8.RealModel
