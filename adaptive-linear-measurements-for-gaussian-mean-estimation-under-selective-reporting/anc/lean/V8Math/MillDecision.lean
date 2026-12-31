import V8Math.FairTarget

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {P Q : Measure ℝ}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {u η τ : ℝ} {B : J → Option I → ℝ} {ψ : (J → ℝ) → ℝ}

def millV (B : J → Option I → ℝ) (u τ : ℝ) := centerLoad B τ/u
def millDecision (B : J → Option I → ℝ) (u τ : ℝ) (ψ : (J → ℝ) → ℝ) (z : J → ℝ) :=
  ((u+centerLoad B τ)/u)*centerPredict B τ u ψ z

omit [Fintype I] in
theorem millDecision_meas (B : J → Option I → ℝ) (u τ : ℝ) (mψ : Measurable ψ) :
    Measurable (millDecision B u τ ψ) := (centerPredict_meas B τ u mψ).const_mul _

theorem millDecision_lp (hp : CenterAlt P u η) (hq : CenterAlt Q u η)
    (B : J → Option I → ℝ) (τ : ℝ) (mψ : Measurable ψ) (bψ : ∀ z, ψ z ∈ Icc (-1:ℝ) 1) :
    MemLp (fun p => millDecision B u τ ψ (centerRead B p)) 2 (centerPair I P Q) := by
  have hh := fairFeature_lp ((centerPredict_meas B τ u mψ).comp (projectRows_meas B))
    (centerPredict_lp hp B τ mψ bψ) (centerPredict_lp hq B τ mψ bψ)
  exact hh.const_mul _

theorem millDecision_identity (hv : leverage B none < 1) (hu : 0 < u) (ht : 0 ≤ τ)
    (ψ : (J → ℝ) → ℝ) (p : Bool × ((I → ℝ) × ℝ)) :
    millDecision B u τ ψ (centerRead B p)-
      fairTarget (residualRow B none) (millV B u τ) p =
      (ψ (projectRows B p.2)-(fairSign p*u+τ*p.2.2))/u := by
  change (u+centerLoad B τ)/u*centerPredict B τ u ψ (projectRows B p.2)-
    (fairSign p+centerLoad B τ/u*centerAux B p.2) = _
  rw [← center_loss_identity hv ht hu]
  field_simp

abbrev millTarget (B : J → Option I → ℝ) (u τ : ℝ) :=
  fairTarget (residualRow B none) (millV B u τ)

theorem millDecision_risk (hv : leverage B none < 1) (hu : 0 < u) (ht : 0 ≤ τ)
    (hp : CenterAlt P u η) (hq : CenterAlt Q u η)
    (mψ : Measurable ψ) (bψ : ∀ z, ψ z ∈ Icc (-1:ℝ) 1) :
    (∫ p, (millDecision B u τ ψ (centerRead B p)-millTarget B u τ p)^2 ∂centerPair I P Q) =
      (centerRisk B τ u ψ P+centerRisk B τ (-u) ψ Q)/2/u^2 := by
  have hm : Measurable (fun p => (millDecision B u τ ψ (centerRead B p)-
      millTarget B u τ p)^2) := (((millDecision_meas B u τ mψ).comp (centerRead_meas B)).sub
    (fairTarget_meas _ _)).pow_const _
  have hi := (millDecision_lp hp hq B τ mψ bψ).sub
    (fairTarget_lp hp hq (residualRow B none) (millV B u τ))
  rw [fairLaw_mean hm hi.integrable_sq]
  unfold millTarget
  simp_rw [millDecision_identity hv hu ht,div_pow,integral_div]
  simp only [fairSign,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_one_mul,centerRisk]
  ring

end
end V8.RealModel
