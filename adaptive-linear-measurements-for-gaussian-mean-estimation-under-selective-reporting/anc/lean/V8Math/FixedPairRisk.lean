import V8Math.RankEntropy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory
variable {I : Type} [Fintype I] {n m : ℕ} {B : Fin n → I → ℝ}
    {P Q : Measure ℝ} {u ε η : ℝ} {v : NNReal}

def noConstraint {I K : Type} (_ : K → I → ℝ) := True

def fixedMinimax (N m : ℕ) (ε : ℝ) :=
  linearMinimax (noConstraint (I := Fin N) (K := Fin m)) false ε

def twoBatchMinimax (N m : ℕ) (ε : ℝ) :=
  linearMinimax (noConstraint (I := Fin N) (K := Fin m)) true ε

theorem noFeedback_decoder (seed : QuerySeed) (d : LinearPlan I (Fin m) seed.space)
    (hd : AllowedPlan noConstraint false d) (s : seed.space) :
    ∃ δ : (Fin m → ℝ) → ℝ, Measurable δ ∧ (∀ y, δ y ∈ Icc (-1:ℝ) 1) ∧
      (fun y => planOutput d (s,y)) = fixedOutput (d.first s) δ := by
  refine ⟨fun y => clipLocation (d.decode (s,y,0)),?_,fun _ => clipLocation_mem _,?_⟩
  · exact measurable_const.max ((d.mdecode.comp (measurable_const.prodMk
      (measurable_id.prodMk measurable_const))).min measurable_const)
  · funext y
    have hzero : secondAnswers d (s,y) = 0 := by
      ext j
      simp [secondAnswers,nextRows,hd.2 rfl s,rowRead]
    rw [planOutput,hzero]
    rfl

theorem plan_squareRisk (seed : QuerySeed) (d : LinearPlan I (Fin m) seed.space)
    (hu : u ∈ Icc (-1:ℝ) 1) (P : Measure ℝ) [IsProbabilityMeasure P] :
    Integrable (fun a => squareRisk P u (fun y => planOutput d (a,y))) seed.law ∧
    (∫ a, squareRisk P u (fun y => planOutput d (a,y)) ∂seed.law) =
      ∫ p, (planOutput d p-u)^2 ∂planLaw I seed P := by
  have hi := planLoss_integrable seed d hu P
  unfold planLaw at hi
  exact ⟨hi.integral_prod_left,(integral_prod _ hi).symm⟩

theorem fixed_pair_lower {L : ℝ} (hu : u ∈ Icc (-1:ℝ) 1)
    (hp : InBand u ε P) (hq : InBand (-u) ε Q)
    (h : ∀ (A : Fin m → I → ℝ) (δ : (Fin m → ℝ) → ℝ), Measurable δ →
      (∀ y, δ y ∈ Icc (-1:ℝ) 1) →
      L ≤ (squareRisk P u (fixedOutput A δ)+squareRisk Q (-u) (fixedOutput A δ))/2) :
    L ≤ linearMinimax (noConstraint (I := I) (K := Fin m)) false ε := by
  let _ := hp.1
  let _ := hq.1
  have hu' : -u ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hu.2],by linarith [hu.1]⟩
  refine le_csInf (planRisks_nonempty (show noConstraint (I := I) (K := Fin m) 0 from trivial)
    _ _) ?_
  rintro _ ⟨seed,d,hd,rfl⟩
  obtain ⟨i₁,e₁⟩ := plan_squareRisk seed d hu P
  obtain ⟨i₂,e₂⟩ := plan_squareRisk seed d hu' Q
  have ht (s : seed.space) : 2*L ≤ squareRisk P u (fun y => planOutput d (s,y)) +
      squareRisk Q (-u) (fun y => planOutput d (s,y)) := by
    obtain ⟨δ,md,bd,he⟩ := noFeedback_decoder seed d hd s
    rw [he]
    linarith only [h (d.first s) δ md bd]
  have hi := integral_mono (integrable_const _) (i₁.add i₂) ht
  simp only [Pi.add_apply,integral_const,probReal_univ,one_smul] at hi
  rw [integral_add i₁ i₂] at hi
  have hb := bddAbove_Icc.mono (planLosses_range seed d ε)
  have h₁ := le_csSup hb (show (∫ a, squareRisk P u (fun y => planOutput d (a,y)) ∂seed.law)
    ∈ planLosses seed d ε from ⟨u,hu,P,hp,e₁⟩)
  have h₂ := le_csSup hb (show (∫ a, squareRisk Q (-u) (fun y => planOutput d (a,y)) ∂seed.law)
    ∈ planLosses seed d ε from ⟨-u,hu',Q,hq,e₂⟩)
  linarith only [hi,h₁,h₂]

end
end V8.RealModel
