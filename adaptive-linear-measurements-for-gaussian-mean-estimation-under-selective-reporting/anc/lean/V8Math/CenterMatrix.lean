import V8Math.CenterTrace
import V8Math.RankEntropy
import V8Math.PlanRename

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

variable {I J : Type} [Fintype I] [Fintype J]

theorem matrix_any_index {B : J → I → ℝ} {q : I → Measure ℝ} [∀ i, IsProbabilityMeasure (q i)]
    (ho : OrthoRows B) (hk : ∀ i, klDiv (q i) standardG ≠ ⊤)
    (hz : ∀ i, (∫ x, x ∂q i) = 0) :
    klDiv ((Measure.pi q).map (observeRows B)) (gaussianRows J) ≤
      ∑ i, ENNReal.ofReal (leverage B i)*klDiv (q i) standardG := by
  classical
  let e := (Fintype.equivFin J).symm
  let R := B ∘ e
  have hr : OrthoRows R := by
    intro j k
    by_cases he : j = k <;> simpa only [Equiv.apply_eq_iff_eq,he,↓reduceIte,R,
      Function.comp_apply] using ho (e j) (e k)
  have ht (i : I) : leverage R i = leverage B i :=
    e.sum_comp (fun j => B j i^2)
  have hm : relabel e ∘ observeRows R = observeRows B := by
    funext y j
    simp only [relabel,Function.comp_apply,observeRows,R,Equiv.apply_symm_apply]
  have hh := klDiv_map_le ((Measure.pi q).map (observeRows R)) (gaussianRows (Fin (Fintype.card J)))
    (relabel_meas e)
  have hp : MeasurePreserving (relabel e) (gaussianRows (Fin (Fintype.card J))) (gaussianRows J) :=
    relabel_law e standardG
  rw [Measure.map_map (relabel_meas e) (observeRows_meas R),hm,hp.map_eq] at hh
  apply hh.trans
  simpa only [ht] using standardMatrix hr hk hz

def centerLaws (I : Type) (P : Measure ℝ) : Option I → Measure ℝ
  | none => standardG
  | some _ => P

instance centerLaws_prob (I : Type) (P : Measure ℝ) [IsProbabilityMeasure P] (i : Option I) :
    IsProbabilityMeasure (centerLaws I P i) := by cases i <;> simp only [centerLaws] <;> infer_instance

abbrev centerInput (I : Type) [Fintype I] (P : Measure ℝ) := (repetitions I P).prod standardG

theorem center_join (I : Type) [Fintype I] (P : Measure ℝ) [IsProbabilityMeasure P] :
    MeasurePreserving (splitRow I).symm (centerInput I P) (Measure.pi (centerLaws I P)) :=
  ⟨(splitRow I).symm.measurable,Measure.pi_map_piOptionEquivProd (centerLaws I P)⟩

omit [Fintype J] in
theorem center_projection_law (B : J → Option I → ℝ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    (centerInput I P).map (projectRows B) = (Measure.pi (centerLaws I P)).map (observeRows B) := by
  rw [← (center_join I P).map_eq,Measure.map_map (observeRows_meas B) (splitRow I).symm.measurable]
  have he : observeRows B ∘ (splitRow I).symm = projectRows B := by
    funext p
    apply congrArg (observeRows B)
    funext i
    cases i <;> rfl
  rw [he]

end
end V8.RealModel
