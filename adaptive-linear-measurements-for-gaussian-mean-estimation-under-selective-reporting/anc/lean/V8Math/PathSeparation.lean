import V8Math.PathRisk

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace ScorePath

variable {I J : Type} [Fintype I] {q : ScorePath} {B : J → I → ℝ}
    {C : I → I → ℝ} {f : (J → ℝ) → ℝ} {K h : ℝ}

theorem law_minus (P : Measure ℝ) [IsProbabilityMeasure P] (B : J → I → ℝ)
    (mf : Measurable f) (hf : UniformBound f) (hh : 0 < h) :
    h^2*(1+(∫ x, pathUse (fun z => f z/h) (-1) (observeRows B x) ∂repetitions I P)) ≤
      squareRisk P (-h) (fixedOutput B f) := by
  have hm : UniformBound (fun z => -f z) := by
    obtain ⟨M,hM,hf'⟩ := hf
    exact ⟨M,hM,fun z => by rw [abs_neg];exact hf' z⟩
  have hu := law_plus P B (f := fun z => -f z) mf.neg hm hh
  have he (z : J → ℝ) :
      pathUse (fun z => -f z/h) 1 z = -pathUse (fun z => f z/h) (-1) z := by
    unfold pathUse pathPay pathDen
    dsimp only
    rw [neg_div,neg_sq,show 2*1* -(f z/h)=2*(-1)*(f z/h) by ring]
    ring
  have hg (x : I → ℝ) : (fixedOutput B (fun z => -f z) x-h)^2 =
      (fixedOutput B f x- -h)^2 := by unfold fixedOutput;ring
  simp only [he,integral_neg,sub_neg_eq_add,squareRisk,hg] at hu ⊢
  exact hu

theorem Regular.binary (hq : q.Regular) (hc : Represents B C) (mf : Measurable f)
    (hf : UniformBound f) (hh : 0 < h)
    (hi : ∀ a ∈ pathInterval, q.information C a ≤ K) :
    h^2*(1-K) ≤ (squareRisk (q.law 1) h (fixedOutput B f)+
      squareRisk (q.law (-1)) (-h) (fixedOutput B f))/2 := by
  let _ := hq.prob 1 (by norm_num [pathInterval])
  let _ := hq.prob (-1) (by norm_num [pathInterval])
  have hp := hq.payoff hc (f := fun z => f z/h) (mf.div_const _) hi
  have hl := law_plus (q.law 1) B mf hf hh
  have hr := law_minus (q.law (-1)) B mf hf hh
  unfold test at hp
  linarith only [hl,hr,mul_le_mul_of_nonneg_left hp (sq_nonneg h)]

end ScorePath

end
end V8.RealModel
