import V8Math.MillDecision

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {P Q : Measure ℝ}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {u η τ : ℝ} {B : J → Option I → ℝ} {ψ : (J → ℝ) → ℝ}

theorem mill_risk (ho : OrthoRows B) (hv : leverage B none < 1)
    (hu : 0 < u) (ht : 0 ≤ τ) (hp : CenterAlt P u η) (hq : CenterAlt Q u η)
    (mψ : Measurable ψ) (bψ : ∀ z, ψ z ∈ Icc (-1:ℝ) 1) :
    1+(1-u^2)*millV B u τ^2-forecastPower (centerPair I P Q) (centerRead B) (millTarget B u τ) ≤
      (centerRisk B τ u ψ P+centerRisk B τ (-u) ψ Q)/2/u^2 := by
  rw [← millDecision_risk hv hu ht hp hq mψ bψ]
  have hf := fairTarget_lp hp hq (residualRow B none) (millV B u τ)
  exact (sub_le_sub (fairTarget_lower hp hq (residualRow_norm ho hv) (millV B u τ)) le_rfl).trans
    (forecast_lower (centerRead_meas B) hf (millDecision_meas B u τ mψ)
      (millDecision_lp hp hq B τ mψ bψ))

def attachAux (B : J → Option I → ℝ) :=
  Sum.elim B (fun _ : Unit => residualRow B none)

theorem attachAux_ortho (ho : OrthoRows B) (hv : leverage B none < 1) :
    OrthoRows (attachAux B) := by
  classical
  have he := augmentedRows_ortho ho hv
  intro i j
  rcases i with i|⟨⟩ <;> rcases j with j|⟨⟩
  · simpa [attachAux,augmentedRows] using he (some i) (some j)
  · simpa [attachAux,augmentedRows] using he (some i) none
  · simpa [attachAux,augmentedRows] using he none (some j)
  · simpa [attachAux,augmentedRows] using he none none

theorem attachAux_trace (ho : OrthoRows B) (hv : leverage B none < 1) :
    sampleTrace (attachAux B) = (Fintype.card J:ℝ) := by
  rw [← center_joint_trace ho hv]
  unfold sampleTrace
  apply Finset.sum_congr rfl
  intro i _
  simp [leverage,attachAux,Fintype.sum_sum_type,Fintype.sum_option,augmentedRows,add_comm]

theorem mill_joint_one (ho : OrthoRows B) (hv : leverage B none < 1)
    (hp : CenterAlt P u η) (hq : CenterAlt Q u η) (he : 0 ≤ η) :
    signPower P Q B+axisPower P Q B (residualRow B none) ≤ 2*(Fintype.card J*η) := by
  have ht := center_joint_entropy (B := B) (A := fun _ : Unit => residualRow B none)
    (attachAux_ortho ho hv) hp hq he
  rw [← attachAux_trace ho hv]
  simpa only [attachAux,Finset.sum_const,Finset.card_univ,Fintype.card_unit,one_smul] using ht

end
end V8.RealModel
