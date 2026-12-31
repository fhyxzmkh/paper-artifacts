import V8Math.PathCost

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace ScorePath

variable {I J : Type} [Fintype I] {q : ScorePath} {B : J → I → ℝ}
    {C : I → I → ℝ} {f : (J → ℝ) → ℝ} {K h : ℝ}

def information (q : ScorePath) (C : I → I → ℝ) (a : ℝ) :=
  ∫ x, q.representative C a x^2 ∂repetitions I (q.law a)

theorem Regular.payoff (hq : q.Regular) (hc : Represents B C) (mf : Measurable f)
    (hi : ∀ a ∈ pathInterval, q.information C a ≤ K) :
    q.test B (pathUse f) 1-q.test B (pathUse f) (-1) ≤ 2*K := by
  let d (a : ℝ) :=
    (∫ x, pathCharge f a (observeRows B x) ∂repetitions I (q.law a))+
    ∫ x, pathUse f a (observeRows B x)*q.representative C a x ∂repetitions I (q.law a)
  apply path_endpoint_bound (d := d)
  · exact fun a ha => hq.derivative ha hc (path_use ha mf) (path_charge_bounded ha f)
  intro a ha
  let _ := hq.prob a ha
  have hp := path_use ha mf
  have hm := (hp.test_bound.comp (observeRows B)).two ((hp.meas a).comp (observeRows_meas B))
    (P := repetitions I (q.law a))
  exact (path_complete_square hm (hq.lp ha C)).trans (hi a ha)

theorem law_plus (P : Measure ℝ) [IsProbabilityMeasure P] (B : J → I → ℝ)
    (mf : Measurable f) (hf : UniformBound f) (hh : 0 < h) :
    h^2*(1-(∫ x, pathUse (fun z => f z/h) 1 (observeRows B x) ∂repetitions I P)) ≤
      squareRisk P h (fixedOutput B f) := by
  have hm : Measurable (fun z => f z/h) := mf.div_const _
  have ha := path_use (a := 1) (by norm_num [pathInterval]) hm
  have hi : Integrable (fun x => pathUse (fun z => f z/h) 1 (observeRows B x))
      (repetitions I P) :=
    (ha.test_bound.comp _).integrable ((ha.meas _).comp (observeRows_meas _))
  have hj : Integrable (fun x => (fixedOutput B f x-h)^2) (repetitions I P) :=
    (((hf.comp _).sub (UniformBound.const h)).sq).integrable
      (((mf.comp (observeRows_meas B)).sub_const _).pow_const _)
  have he : (1:ℝ) = ∫ _ : I → ℝ, (1:ℝ) ∂repetitions I P := by simp
  rw [show 1-(∫ x, pathUse (fun z => f z/h) 1 (observeRows B x) ∂repetitions I P) =
    ∫ x, (1:ℝ)-pathUse (fun z => f z/h) 1 (observeRows B x) ∂repetitions I P by
      rw [integral_sub (integrable_const _) hi,← he],← integral_const_mul]
  apply integral_mono (((integrable_const _).sub' hi).const_mul _) hj
  intro x
  have hu := path_pay_plus (f (observeRows B x)/h)
  change h^2*(1-pathPay 1 (f (observeRows B x)/h)) ≤ (f (observeRows B x)-h)^2
  apply (mul_le_mul_of_nonneg_left (show 1-pathPay 1 (f (observeRows B x)/h) ≤
    (f (observeRows B x)/h-1)^2 by linarith only [hu]) (sq_nonneg h)).trans
  exact le_of_eq (by field_simp)

end ScorePath

end
end V8.RealModel
