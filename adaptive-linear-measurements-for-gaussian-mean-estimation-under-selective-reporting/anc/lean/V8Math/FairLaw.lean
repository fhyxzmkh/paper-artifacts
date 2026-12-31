import V8Math.CenterTests

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {X : Type} [MeasurableSpace X] {P Q : Measure X} {f : Bool × X → ℝ}

def fairLaw (P Q : Measure X) :=
  (2:ENNReal)⁻¹ • (P.map (Prod.mk true)+Q.map (Prod.mk false))

theorem tag_meas (b : Bool) : Measurable (Prod.mk b : X → Bool × X) :=
  measurable_const.prodMk measurable_id'

instance fairLaw_prob (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (fairLaw P Q) := by
  constructor
  rw [fairLaw,smul_apply,smul_eq_mul,add_apply,Measure.map_apply
    (tag_meas _) MeasurableSet.univ,Measure.map_apply (tag_meas _) MeasurableSet.univ,
    preimage_univ,preimage_univ,measure_univ,measure_univ,mul_add,mul_one,ENNReal.inv_two_add_inv_two]

theorem fairLaw_int (mf : Measurable f) :
    Integrable f (fairLaw P Q) ↔
      Integrable (fun x => f (true,x)) P ∧ Integrable (fun x => f (false,x)) Q := by
  rw [fairLaw,integrable_smul_measure (by norm_num : (2:ENNReal)⁻¹ ≠ 0)
    (by norm_num),integrable_add_measure,integrable_map_measure mf.aestronglyMeasurable
    (tag_meas _).aemeasurable,integrable_map_measure mf.aestronglyMeasurable (tag_meas _).aemeasurable]
  rfl

theorem fairLaw_mean (mf : Measurable f) (hi : Integrable f (fairLaw P Q)) :
    (∫ p, f p ∂fairLaw P Q) = ((∫ x, f (true,x) ∂P)+(∫ x, f (false,x) ∂Q))/2 := by
  rw [fairLaw,integrable_smul_measure (by norm_num : (2:ENNReal)⁻¹ ≠ 0)
    (by norm_num)] at hi
  rw [fairLaw,integral_smul_measure,integral_add_measure hi.left_of_add_measure hi.right_of_add_measure,
    integral_map (tag_meas _).aemeasurable mf.aestronglyMeasurable,
    integral_map (tag_meas _).aemeasurable mf.aestronglyMeasurable,smul_eq_mul]
  norm_num
  ring

theorem fairLaw_lp (mf : Measurable f) :
    MemLp f 2 (fairLaw P Q) ↔
      MemLp (fun x => f (true,x)) 2 P ∧ MemLp (fun x => f (false,x)) 2 Q := by
  have mt : Measurable (fun x => f (true,x)) := mf.comp (tag_meas true)
  have mu : Measurable (fun x => f (false,x)) := mf.comp (tag_meas false)
  rw [memLp_two_iff_integrable_sq mf.aestronglyMeasurable,fairLaw_int (mf.pow_const (2:ℕ)),
    memLp_two_iff_integrable_sq mt.aestronglyMeasurable,
    memLp_two_iff_integrable_sq mu.aestronglyMeasurable]

def fairSign (p : Bool × X) : ℝ := if p.1 then 1 else -1

theorem fairSign_meas : Measurable (fairSign (X := X)) :=
  Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_const measurable_const

theorem fairSign_lp (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    MemLp fairSign 2 (fairLaw P Q) := by
  apply (fairLaw_lp fairSign_meas).mpr
  exact ⟨memLp_const 1,memLp_const (-1)⟩

end
end V8.RealModel
