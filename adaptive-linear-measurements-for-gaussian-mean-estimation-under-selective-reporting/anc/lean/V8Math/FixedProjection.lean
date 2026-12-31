import V8Math.PathProjection
import V8Math.RedrawCoordinate

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ}

theorem OrthoBlock.energy {B : J → I → ℝ} (h : OrthoBlock B) (x : I → ℝ) :
    vectorEnergy (spanPart B x) = vectorEnergy (observeRows B x) := by
  unfold vectorEnergy
  rw [← spanPart_symm,h.spanPart_idem,spanPart_inner]

theorem pathProjection_span {B : Fin n → I → ℝ} {C : J → I → ℝ}
    (he : SameRowSpace B C) (ho : OrthoRows C) (x : I → ℝ) :
    pathProjection B x = spanPart C x := by
  funext i
  rw [pathProjection,Pi.sub_apply,residualMap_dot he ho,spanPart_read]
  change x i - rowRead (unitRow i - projectionRow C i) x = _
  rw [rowRead_sub,rowRead_unit,sub_sub_cancel]

variable {q : Measure ℝ} [IsProbabilityMeasure q] {f : ℝ → ℝ}

theorem coord_map (mf : Measurable f) (q : Measure ℝ) [IsProbabilityMeasure q] (I : Type)
    [Fintype I] : MeasurePreserving (fun x : I → ℝ => f ∘ x)
      (Measure.pi (fun _ : I => q)) (Measure.pi (fun _ : I => q.map f)) :=
  measurePreserving_pi (fun _ : I => q) (fun _ => q.map f) (fun _ => ⟨mf,rfl⟩)

theorem coordEnergy_int (hf : MemLp f 2 q) (I : Type) [Fintype I] :
    Integrable (fun x => vectorEnergy (f ∘ x)) (Measure.pi (fun _ : I => q)) := by
  simp_rw [vectorEnergy_eq]
  exact integrable_finsetSum _ fun i _ =>
    (hf.comp_measurePreserving (measurePreserving_eval (fun _ : I => q) i)).integrable_sq

theorem coordEnergy_eq (mf : Measurable f) (hf : MemLp f 2 q) (I : Type) [Fintype I] :
    (∫ x, vectorEnergy (f ∘ x) ∂Measure.pi (fun _ : I => q)) =
      Fintype.card I * ∫ x, f x^2 ∂q := by
  have hi (i : I) : Integrable (fun x => f (x i)^2) (Measure.pi (fun _ : I => q)) :=
    (hf.comp_measurePreserving (measurePreserving_eval (fun _ : I => q) i)).integrable_sq
  simp only [vectorEnergy_eq,Function.comp_apply]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [fun i : I => sample_eval q i (f := fun x => f x^2) (by fun_prop)]
  simp

theorem fixed_projection (B : Fin n → I → ℝ) (mf : Measurable f) (hf : MemLp f 2 q)
    (hz : (∫ t, f t ∂q) = 0) :
    (∫ x, vectorEnergy (pathProjection B (f ∘ x)) ∂Measure.pi (fun _ : I => q)) ≤
      n * ∫ x, f x^2 ∂q := by
  classical
  obtain ⟨k,hk,C,ho,he⟩ := exists_ortho_rows B
  rw [Fintype.card_fin] at hk
  let _ : IsProbabilityMeasure (q.map f) := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  have hi : MemLp (fun y => y) 2 (q.map f) :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable mf.aemeasurable).mpr hf
  have hj : (∫ y, y ∂q.map f) = 0 := by
    rw [integral_map mf.aemeasurable measurable_id'.aestronglyMeasurable]
    exact hz
  have hs : (∫ y, y^2 ∂q.map f) = ∫ y, f y^2 ∂q :=
    integral_map mf.aemeasurable (measurable_id'.pow_const _).aestronglyMeasurable
  have hm : Measurable (fun x => vectorEnergy (observeRows C x)) := by
    unfold vectorEnergy observeRows rowRead;fun_prop
  simp_rw [pathProjection_span he ho,ho.block.energy]
  rw [← preserved_integral (coord_map mf q I) hm]
  simp only [vectorEnergy_eq,observeRows]
  rw [integral_finsetSum _ (fun j _ => (rowRead_lp hi (C j)).integrable_sq)]
  have hunit (j : Fin k) : (∑ i, C j i^2) = 1 := by
    rw [← vectorEnergy_eq]
    exact (ho j j).trans (ite_eq_left rfl)
  simp_rw [fun j => rowRead_second hi hj (C j),hunit,one_mul,hs]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
    (integral_nonneg (fun x => sq_nonneg _))

end
end V8.RealModel
