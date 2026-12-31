import V8Math.StandardMatrix
import V8Math.LatentRotation

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

variable {I : Type} [Fintype I] {n : ℕ} {B : Fin n → I → ℝ}
    {q : I → Measure ℝ} [∀ i, IsProbabilityMeasure (q i)]

def whiten (v : NNReal) (x : ℝ) := (√(v:ℝ))⁻¹*x
def atVariance (I : Type) [Fintype I] (v : NNReal) :=
  Measure.pi (fun _ : I => gaussianReal 0 v)

theorem whiten_meas (v : NNReal) : Measurable (whiten v) := measurable_id'.const_mul _

theorem whiten_prob (v : NNReal) (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (P.map (whiten v)) :=
  (Measure.isProbabilityMeasure_map_iff (whiten_meas v).aemeasurable).mpr inferInstance

theorem whiten_law {v : NNReal} (hv : 0 < v) :
    (gaussianReal 0 v).map (whiten v) = standardG := by
  have h : (0:ℝ) < v := hv
  rw [← (standard_scale v).map_eq,Measure.map_map (whiten_meas v) (standard_scale v).measurable]
  have he : whiten v ∘ (fun x => √(v:ℝ)*x) = id := by
    funext x
    exact inv_mul_cancel_left₀ (Real.sqrt_pos_of_pos h).ne' _
  rw [he,Measure.map_id]

theorem whiten_KL {v : NNReal} (hv : 0 < v) (P : Measure ℝ) [IsProbabilityMeasure P] :
    klDiv (P.map (whiten v)) standardG ≤ klDiv P (gaussianReal 0 v) := by
  rw [← whiten_law hv]
  exact klDiv_map_le _ _ (whiten_meas v)

theorem whiten_mean (v : NNReal) (P : Measure ℝ) (hz : (∫ x, x ∂P) = 0) :
    (∫ x, x ∂P.map (whiten v)) = 0 := by
  rw [integral_map (whiten_meas v).aemeasurable measurable_id'.aestronglyMeasurable]
  unfold whiten
  rw [integral_const_mul,hz,mul_zero]

theorem rows_scale (I : Type) [Fintype I] (v : NNReal) :
    MeasurePreserving (fun x : I → ℝ => √(v:ℝ) • x) (gaussianRows I) (atVariance I v) :=
  measurePreserving_pi (fun _ : I => standardG) (fun _ => gaussianReal 0 v)
    (f := fun _ x => √(v:ℝ)*x) (fun _ => standard_scale v)

theorem observe_unwhiten {v : NNReal} (hv : 0 < v) (B : Fin n → I → ℝ) (q : I → Measure ℝ)
    [∀ i, IsProbabilityMeasure (q i)] :
    ((Measure.pi (fun i => (q i).map (whiten v))).map (observeRows B)).map
      (fun y => √(v:ℝ) • y) = (Measure.pi q).map (observeRows B) := by
  have h : (0:ℝ) < v := hv
  let _ := fun i => whiten_prob v (q i)
  have hw := measurePreserving_pi q (fun i => (q i).map (whiten v))
    (f := fun _ => whiten v) (fun _ => ⟨whiten_meas v,rfl⟩)
  rw [Measure.map_map (rows_scale (Fin n) v).measurable (observeRows_meas B),
    map_before_preserving hw ((rows_scale (Fin n) v).measurable.comp (observeRows_meas B))]
  congr 1
  funext x j
  change √(v:ℝ)*rowRead (B j) ((√(v:ℝ))⁻¹ • x) = rowRead (B j) x
  rw [rowRead_snd_scale,mul_inv_cancel_left₀ (Real.sqrt_pos_of_pos h).ne']

/-- Matrix entropy contraction (matrix), for any positive variance and
    independent centered coordinates with finite relative entropy.
    Absolute continuity follows from finiteness. -/
theorem paper_matrix {v : NNReal} (hv : 0 < v) (ho : OrthoRows B)
    (hk : ∀ i, klDiv (q i) (gaussianReal 0 v) ≠ ⊤) (hz : ∀ i, (∫ x, x ∂q i) = 0) :
    klDiv ((Measure.pi q).map (observeRows B)) (atVariance (Fin n) v) ≤
      ∑ i, ENNReal.ofReal (leverage B i)*klDiv (q i) (gaussianReal 0 v) := by
  let p := fun i => (q i).map (whiten v)
  let _ : ∀ i, IsProbabilityMeasure (p i) := fun i => whiten_prob v (q i)
  have h (i) : klDiv (p i) standardG ≠ ⊤ :=
    ne_top_of_le_ne_top (hk i) (whiten_KL hv (q i))
  have hh := standardMatrix ho h (fun i => whiten_mean v _ (hz i))
  let _ : IsProbabilityMeasure ((Measure.pi p).map (observeRows B)) :=
    (Measure.isProbabilityMeasure_map_iff (observeRows_meas B).aemeasurable).mpr inferInstance
  have hu := klDiv_map_le ((Measure.pi p).map (observeRows B)) (gaussianRows (Fin n))
    (rows_scale (Fin n) v).measurable
  unfold p at hu
  rw [observe_unwhiten hv,(rows_scale (Fin n) v).map_eq] at hu
  exact hu.trans (hh.trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (whiten_KL hv (q i)) bot_le))

end
end V8.RealModel
