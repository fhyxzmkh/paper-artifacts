import V8Math.SearchConcentration
import V8Math.FreshList

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 180000

namespace V8.RealModel
noncomputable section

theorem InBand.centered_sum_subgaussian {I : Type} [Fintype I] {μ ε : ℝ}
    {P : Measure ℝ} (hp : InBand μ ε P) (he : ε ∈ Icc (0:ℝ) (1/2)) (s : Finset I) :
    HasSubgaussianMGF (fun y : I → ℝ => ∑ i ∈ s, (y i-(∫ x, x ∂P)))
      (s.card * (9/2 : NNReal)) (listLaw I P) := by
  let _ := hp.1
  let X := fun (i : I) (y : I → ℝ) => y i - (∫ x, x ∂P)
  have hI := iIndepFun_pi (μ:=fun _ : I => P) (X:=fun _ => id) (fun _ => aemeasurable_id)
  have hInd : iIndepFun X (listLaw I P) :=
    hI.comp (fun _ x => x-(∫ y, y ∂P)) (fun _ => measurable_id'.sub_const _)
  have hEach (i : I) : HasSubgaussianMGF (X i) (9/2 : NNReal) (listLaw I P) := by
    have hEval := measurePreserving_eval (fun _ : I => P) i
    have hSrc : HasSubgaussianMGF (fun x => x-(∫ y, y ∂P)) (9/2 : NNReal)
        ((listLaw I P).map (Function.eval i)) := by
      rw [hEval.map_eq]
      exact hp.report_subgaussian he
    exact HasSubgaussianMGF.of_map (Y:=Function.eval i)
      (X:=fun x : ℝ => x-(∫ y, y ∂P)) hEval.aemeasurable hSrc
  have h := HasSubgaussianMGF.sum_of_iIndepFun hInd (s:=s) (fun i _ => hEach i)
  simpa only [Finset.sum_const,nsmul_eq_mul] using h

theorem InBand.centered_sum_tails {I : Type} [Fintype I] {μ ε : ℝ}
    {P : Measure ℝ} (hp : InBand μ ε P) (he : ε ∈ Icc (0:ℝ) (1/2)) (s : Finset I)
    {w : ℝ} (hw : 0 ≤ w) :
    let X := fun y : I → ℝ => ∑ i ∈ s, (y i-(∫ x, x ∂P))
    (listLaw I P).real {y | w ≤ X y} ≤ exp (-w^2/(9*s.card)) ∧
      (listLaw I P).real {y | w ≤ -X y} ≤ exp (-w^2/(9*s.card)) := by
  intro X
  have h := hp.centered_sum_subgaussian he s
  have heq : 2 * ((s.card * (9/2 : NNReal) : NNReal) : ℝ) = 9*(s.card:ℝ) := by
    push_cast
    ring
  have hplus := h.measure_ge_le hw
  have hminus := h.neg.measure_ge_le hw
  rw [heq] at hplus hminus
  exact ⟨hplus,hminus⟩

theorem InBand.centered_sum_abs_tail {I : Type} [Fintype I] {μ ε : ℝ}
    {P : Measure ℝ} (hp : InBand μ ε P) (he : ε ∈ Icc (0:ℝ) (1/2)) (s : Finset I)
    {w : ℝ} (hw : 0 ≤ w) :
    (listLaw I P).real {y | w ≤ |∑ i ∈ s, (y i-(∫ x, x ∂P))|} ≤
      2*exp (-w^2/(9*s.card)) := by
  let _ := hp.1
  let X := fun y : I → ℝ => ∑ i ∈ s, (y i-(∫ x, x ∂P))
  have heq : {y | w ≤ |X y|} = {y | w ≤ X y} ∪ {y | w ≤ -X y} := by
    ext y
    simp [abs_eq_max_neg,le_max_iff]
  have h := hp.centered_sum_tails he s hw
  change (listLaw I P).real {y | w ≤ |X y|} ≤ _
  rw [heq]
  exact (measureReal_union_le _ _).trans ((add_le_add h.1 h.2).trans_eq (by ring))

end
end V8.RealModel

