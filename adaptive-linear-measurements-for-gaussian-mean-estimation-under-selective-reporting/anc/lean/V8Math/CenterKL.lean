import V8Math.CenterMatrix

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

variable {I J : Type} [Fintype I] [Fintype J] {B : J → Option I → ℝ}
  {P : Measure ℝ} [IsProbabilityMeasure P] {η : ℝ}

def centerAux (B : J → Option I → ℝ) (p : (I → ℝ) × ℝ) :=
  rowRead (residualRow B none) (appendReal p.1 p.2)

def centerJoint (B : J → Option I → ℝ) (p : (I → ℝ) × ℝ) :=
  (projectRows B p,centerAux B p)

theorem centerJoint_split (B : J → Option I → ℝ) :
    centerJoint B = splitRow J ∘ projectRows (augmentedRows B none) := by
  funext p
  exact Prod.ext (funext fun _ => rfl) rfl

theorem centerJoint_meas (B : J → Option I → ℝ) : Measurable (centerJoint B) := by
  rw [centerJoint_split]
  exact (splitRow J).measurable.comp (projectRows_meas _)

theorem centerAux_meas (B : J → Option I → ℝ) : Measurable (centerAux B) :=
  (centerJoint_meas B).snd

theorem center_projection_kl (ho : OrthoRows B) (hk : klDiv P standardG ≤ ENNReal.ofReal η)
    (hz : (∫ x, x ∂P) = 0) :
    klDiv ((centerInput I P).map (projectRows B)) (gaussianRows J) ≤
      ENNReal.ofReal (sampleTrace B*η) := by
  have hh (i : Option I) : klDiv (centerLaws I P i) standardG ≠ ⊤ := by
    cases i with
    | none => simp [centerLaws,klDiv_self]
    | some _ => exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk
  have hm (i : Option I) : (∫ x, x ∂centerLaws I P i) = 0 := by
    cases i with
    | none => rw [centerLaws,integral_id_gaussianReal]
    | some _ => exact hz
  rw [center_projection_law]
  apply (matrix_any_index ho hh hm).trans
  simp only [Fintype.sum_option,centerLaws,klDiv_self,mul_zero,zero_add]
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ => leverage_nonneg B (some i)),
    ENNReal.ofReal_mul (sampleTrace_nonneg B)]
  exact mul_le_mul_of_nonneg_left hk bot_le

theorem center_joint_kl (ho : OrthoRows B) (hv : leverage B none < 1)
    (hk : klDiv P standardG ≤ ENNReal.ofReal η) (hz : (∫ x, x ∂P) = 0) :
    klDiv ((centerInput I P).map (centerJoint B)) ((gaussianRows J).prod standardG) ≤
      ENNReal.ofReal (Fintype.card J*η) := by
  have ht := center_projection_kl (augmentedRows_ortho ho hv) hk hz
  rw [center_joint_trace ho hv] at ht
  rw [centerJoint_split,← Measure.map_map (splitRow J).measurable (projectRows_meas _),
    ← (splitRow_preserving J).map_eq]
  exact (klDiv_map_le _ _ (splitRow J).measurable).trans ht

end
end V8.RealModel
