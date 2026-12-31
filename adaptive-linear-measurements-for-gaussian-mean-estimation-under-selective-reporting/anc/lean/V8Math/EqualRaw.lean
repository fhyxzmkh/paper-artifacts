import V8Math.EqualProduct
import V8Math.RecordRisk
import V8Math.Regroup
import V8Math.PlanRename

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def rawBlock (b : ℕ) (x : Fin b → ℝ) := ∑ i, x i

theorem rawBlock_meas (b : ℕ) : Measurable (rawBlock b) :=
  Finset.measurable_sum _ fun i _ => measurable_pi_apply i

def equalRecord (n b : ℕ) (P : Measure ℝ) :=
  copies ((copies P b).map (rawBlock b)) n

instance rawBlock_prob (b : ℕ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure ((copies P b).map (rawBlock b)) :=
  (Measure.isProbabilityMeasure_map_iff (rawBlock_meas _).aemeasurable).mpr inferInstance

instance equalRecord_prob (n b : ℕ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (equalRecord n b P) := by unfold equalRecord;infer_instance

/-- Any fixed partition into n blocks of b reports, including any ordering
    of the reports and of the outputs, has this product law. -/
theorem equalRecord_partition {I : Type} [Fintype I] {n b : ℕ}
    (e : I ≃ Fin n × Fin b) (P : Measure ℝ) [IsProbabilityMeasure P] :
    MeasurePreserving (fun x i => ∑ j, x (e.symm (i,j))) (repetitions I P) (equalRecord n b P) := by
  have hr := (curry_law (Fin n) (Fin b) P).comp (relabel_law e P)
  have hm := measurePreserving_pi (fun _ : Fin n => copies P b)
    (fun _ => (copies P b).map (rawBlock b)) (f := fun _ => rawBlock b)
    (fun _ => ⟨rawBlock_meas _,rfl⟩)
  exact hm.comp hr

namespace EqualGroups

def restore (b : ℕ) (x : ℝ) := √v*(√(b:ℝ)*x)
theorem restore_meas (b : ℕ) : Measurable (restore b) := by unfold restore;fun_prop

theorem restore_standard (P : Measure ℝ) [IsProbabilityMeasure P] {b : ℕ} (hb : 0 < b) :
    MeasurePreserving (restore b) (standardizedLaw (standardized P) b)
      ((copies P b).map (rawBlock b)) := by
  have hh := measurePreserving_pi (fun _ : Fin b => P) (fun _ => standardized P)
    (f := fun _ => whiten v₀) (fun _ => ⟨whiten_meas _,rfl⟩)
  have hs := (standardSum_preserving hb).measurable
  have he : restore b ∘ standardSum b ∘ (fun x i => whiten v₀ (x i)) = rawBlock b := by
    funext x
    have hp : 0 < √(b:ℝ) := by positivity
    simp only [Function.comp_apply,restore,standardSum_eq,whiten,show (v₀:ℝ) = v from rfl,
      ← Finset.mul_sum,mul_div_cancel₀ _ hp.ne',mul_inv_cancel_left₀ (Real.sqrt_pos_of_pos v_pos).ne']
    rfl
  refine ⟨restore_meas b,?_⟩
  rw [standardizedLaw,← hh.map_eq,Measure.map_map hs hh.measurable,
    Measure.map_map (restore_meas b) (hs.comp hh.measurable),he]

theorem restore_all (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ) {b : ℕ} (hb : 0 < b) :
    MeasurePreserving (fun x i => restore b (x i)) (copies (standardizedLaw (standardized P) b) n)
      (equalRecord n b P) :=
  measurePreserving_pi (fun _ : Fin n => standardizedLaw (standardized P) b)
    (fun _ => (copies P b).map (rawBlock b)) (f := fun _ => restore b)
    (fun _ => restore_standard P hb)

theorem standard_prob (P : Measure ℝ) [IsProbabilityMeasure P] {b : ℕ} (hb : 0 < b) :
    IsProbabilityMeasure (standardizedLaw (standardized P) b) :=
  (Measure.isProbabilityMeasure_map_iff
    (standardSum_preserving hb).measurable.aemeasurable).mpr inferInstance

end EqualGroups

end
end V8.RealModel
