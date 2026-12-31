import V8Math.RiskReflect
import V8Math.CapRisk

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem curry_law (I J : Type) [Fintype I] [Fintype J] (P : Measure ℝ) [IsProbabilityMeasure P] :
    MeasurePreserving (MeasurableEquiv.curry I J ℝ) (Measure.pi fun _ : I × J => P)
      (Measure.pi fun _ : I => Measure.pi fun _ : J => P) := by
  apply MeasurePreserving.symm (MeasurableEquiv.curry I J ℝ).symm
  refine ⟨(MeasurableEquiv.curry I J ℝ).symm.measurable,?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [(MeasurableEquiv.curry I J ℝ).symm.map_apply]
  have he : (MeasurableEquiv.curry I J ℝ).symm ⁻¹' pi univ s =
      pi univ (fun i => pi univ fun j => s (i,j)) := by
    ext x
    simp only [mem_preimage,MeasurableEquiv.coe_curry_symm,Set.mem_pi,mem_univ,
      forall_true_left,Prod.forall,Function.uncurry_apply_pair]
  rw [he,Measure.pi_pi,Fintype.prod_prod_type]
  exact Finset.prod_congr rfl (fun _ _ => Measure.pi_pi _ _)

def boolPair : (Bool → ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun y := (y true,y false)
  invFun p b := if b then p.1 else p.2
  left_inv y := by funext b;cases b <;> rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_pi_apply true).prodMk (measurable_pi_apply false)
  measurable_invFun := by apply Measurable.of_eval;intro b;cases b <;> simp <;> fun_prop

theorem boolPair_law (P : Measure ℝ) [IsProbabilityMeasure P] :
    MeasurePreserving boolPair (Measure.pi fun _ : Bool => P) (P.prod P) := by
  apply MeasurePreserving.symm boolPair.symm
  refine ⟨boolPair.symm.measurable,?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [boolPair.symm.map_apply]
  have he : boolPair.symm ⁻¹' pi univ s = (s true) ×ˢ (s false) := by
    ext x
    simp only [mem_preimage,Set.mem_pi,mem_univ,forall_true_left,mem_prod,Bool.forall_bool]
    exact and_comm
  rw [he,Measure.prod_prod]
  simp [mul_comm]

def finTriple (x : Fin 3 → ℝ) : Group3 := (x 0,x 1,x 2)

theorem finTriple_law (P : Measure ℝ) [IsProbabilityMeasure P] :
    MeasurePreserving finTriple (copies P 3) (groupLaw P P P) := by
  have h₁ := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => P) 0
  have h₂ := measurePreserving_piFinTwo (fun _ : Fin 2 => P)
  exact ((MeasurePreserving.id P).prod h₂).comp h₁

end
end V8.RealModel
