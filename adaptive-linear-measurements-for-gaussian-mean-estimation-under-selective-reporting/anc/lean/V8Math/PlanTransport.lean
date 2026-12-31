import V8Math.PlanRename
import V8Math.ComplexPairRows

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J K L S : Type} [MeasurableSpace S] [Fintype I] [Fintype J]

theorem rename_loss (e : I ≃ J) (u : K ≃ L) (seed : QuerySeed) (d : LinearPlan J L seed.space)
    (P : Measure ℝ) [IsProbabilityMeasure P] (μ : ℝ) :
    (∫ z, (planOutput (renamePlan e u d) z-μ)^2 ∂planLaw I seed P) =
      ∫ z, (planOutput d z-μ)^2 ∂planLaw J seed P := by
  have hv := (MeasurePreserving.id seed.law).prod (relabel_law e P)
  have hm : Measurable (fun z => (planOutput d z-μ)^2) :=
    ((planOutput_meas d).sub_const _).pow_const _
  unfold planLaw
  rw [preserved_integral hv hm]
  exact integral_congr_ae (ae_of_all _ fun ⟨s,x⟩ =>
    congrArg (fun a => (a-μ)^2) (rename_output e u d s x))

theorem rename_losses (e : I ≃ J) (u : K ≃ L) (seed : QuerySeed)
    (d : LinearPlan J L seed.space) (ε : ℝ) :
    planLosses seed (renamePlan e u d) ε = planLosses seed d ε := by
  ext x
  constructor
  · rintro ⟨μ,hμ,P,hP,rfl⟩
    let _ := hP.1
    exact ⟨μ,hμ,P,hP,rename_loss e u seed d P μ⟩
  · rintro ⟨μ,hμ,P,hP,rfl⟩
    let _ := hP.1
    exact ⟨μ,hμ,P,hP,(rename_loss e u seed d P μ).symm⟩

theorem rename_allowed {C : (K → I → ℝ) → Prop} {D : (L → J → ℝ) → Prop}
    {b : Bool} (e : I ≃ J) (u : K ≃ L) (hc : ∀ a, D a → C (renameRows e u a))
    {d : LinearPlan J L S} (hd : AllowedPlan D b d) :
    AllowedPlan C b (renamePlan e u d) := by
  constructor
  · rintro ⟨s,x⟩
    rw [rename_realized]
    exact hc _ (hd.1 _)
  · intro hb s a
    funext k i
    exact congrFun (congrFun (hd.2 hb s (relabel u a)) (u k)) (e i)

theorem rename_risks {C : (K → I → ℝ) → Prop} {D : (L → J → ℝ) → Prop}
    (e : I ≃ J) (u : K ≃ L) (hc : ∀ a, D a → C (renameRows e u a)) (b : Bool) (ε : ℝ) :
    planRisks D b ε ⊆ planRisks C b ε := by
  rintro _ ⟨seed,d,hd,rfl⟩
  exact ⟨seed,renamePlan e u d,rename_allowed e u hc hd,
    congrArg sSup (rename_losses e u seed d ε).symm⟩

theorem rename_minimax {C : (K → I → ℝ) → Prop} {D : (L → J → ℝ) → Prop}
    (e : I ≃ J) (u : K ≃ L) (hc : ∀ a, D a ↔ C (renameRows e u a)) (b : Bool) (ε : ℝ) :
    linearMinimax C b ε = linearMinimax D b ε := by
  have hr (a : K → I → ℝ) (ha : C a) : D (renameRows e.symm u.symm a) := by
    rw [hc]
    have he : renameRows e u (renameRows e.symm u.symm a) = a := by
      funext i j
      simp only [renameRows,Equiv.symm_apply_apply]
    rwa [he]
  exact congrArg sInf (Set.Subset.antisymm (rename_risks e.symm u.symm hr b ε)
    (rename_risks e u (fun a => (hc a).mp) b ε))

end
end V8.RealModel
