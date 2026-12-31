import V8Math.AdaptivePosterior
import V8Math.OrthoBlock
import V8Math.RowTilt

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ}

def vectorEnergy (x : I → ℝ) := rowRead x x
def pathProjection (B : Fin n → I → ℝ) (x : I → ℝ) := x-residualMap B x

theorem vectorEnergy_eq (x : I → ℝ) : vectorEnergy x = ∑ i, x i^2 := by
  simp only [vectorEnergy,rowRead,sq]

theorem vectorEnergy_nonneg (x : I → ℝ) : 0 ≤ vectorEnergy x :=
  (sq_nonneg (normRow x)).trans_eq (normRow_sq x)

theorem vectorEnergy_meas : Measurable (vectorEnergy (I := I)) := by
  unfold vectorEnergy rowRead;fun_prop

theorem vectorEnergy_scale (a : ℝ) (x : I → ℝ) : vectorEnergy (a • x) = a^2*vectorEnergy x := by
  rw [vectorEnergy,vectorEnergy,rowRead_scale,rowRead_snd_scale]
  ring

theorem rowRead_budget (x y : I → ℝ) : |rowRead x y| ≤ (vectorEnergy x+vectorEnergy y)/2 := by
  have h := vectorEnergy_nonneg (x-y)
  have k := vectorEnergy_nonneg (x+y)
  rw [vectorEnergy,rowRead_sub,rowRead_snd_sub,rowRead_snd_sub,rowRead_symm y x] at h
  rw [vectorEnergy,rowRead_add,rowRead_snd_add,rowRead_snd_add,rowRead_symm y x] at k
  unfold vectorEnergy
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem pathProjection_meas :
    Measurable (fun p : (Fin n → I → ℝ) × (I → ℝ) => pathProjection p.1 p.2) :=
  measurable_snd.sub (residualMap_meas _)

theorem pathProjection_scale (B : Fin n → I → ℝ) (x : I → ℝ) (a : ℝ) :
    pathProjection B (a • x) = a • pathProjection B x := by
  rw [pathProjection,(residualMap_spec B).scale,← smul_sub,pathProjection]

theorem pathProjection_block {B : Fin n → I → ℝ} (h : OrthoBlock B) (x : I → ℝ) :
    pathProjection B x = spanPart B x := by
  rw [pathProjection,h.residual,sub_sub_cancel]

theorem residual_energy (B : Fin n → I → ℝ) (x : I → ℝ) :
    rowRead x (residualMap B x) = vectorEnergy (residualMap B x) := by
  rw [vectorEnergy,(residualMap_spec B).symmetric,(residualMap_spec B).idempotent]

theorem pathProjection_energy (B : Fin n → I → ℝ) (x : I → ℝ) :
    vectorEnergy (pathProjection B x)+vectorEnergy (residualMap B x) = vectorEnergy x := by
  rw [pathProjection,vectorEnergy,rowRead_sub,rowRead_snd_sub,rowRead_snd_sub,
    rowRead_symm (residualMap B x) x,residual_energy,vectorEnergy,vectorEnergy]
  ring

theorem pathProjection_contract (B : Fin n → I → ℝ) (x : I → ℝ) :
    vectorEnergy (pathProjection B x) ≤ vectorEnergy x :=
  (le_add_of_nonneg_right (vectorEnergy_nonneg _)).trans_eq (pathProjection_energy B x)

theorem redraw_read (B : Fin n → I → ℝ) (w x y : I → ℝ) :
    rowRead w (redraw B x y) =
      rowRead (pathProjection B w) x + rowRead (residualMap B w) y := by
  rw [redraw,rowRead_snd_add,← (residualMap_spec B).symmetric,rowRead_snd_sub,
    pathProjection,rowRead_sub]
  ring

theorem redraw_weight (B : Fin n → I → ℝ) (w x y : I → ℝ) :
    rowWeight w (redraw B x y) =
      rowWeight (pathProjection B w) x * rowWeight (residualMap B w) y := by
  rw [rowWeight,redraw_read,rowWeight,rowWeight,← Real.exp_add]
  congr 1
  simp only [← vectorEnergy_eq]
  linarith only [pathProjection_energy B w]

end
end V8.RealModel
