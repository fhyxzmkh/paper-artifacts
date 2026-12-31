import V8Math.GaussianRemainder
import V8Math.GaussianParts

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {κ : Type} [Fintype κ] {v : κ → ℝ}

theorem rowRead_add (x y w : κ → ℝ) : rowRead (x+y) w = rowRead x w + rowRead y w := by
  simp [rowRead,add_mul,Finset.sum_add_distrib]

theorem rowRead_line (x v w : κ → ℝ) (s : ℝ) :
    rowRead w (x+s • v) = rowRead w x+s*rowRead w v := by
  rw [rowRead_symm,rowRead_add,rowRead_scale,rowRead_symm x,rowRead_symm v]

theorem rowRead_pos {v : κ → ℝ} (hv : v ≠ 0) : 0 < rowRead v v := by
  have h : ∃ i, v i ≠ 0 := by
    by_contra! hh
    exact hv (funext hh)
  obtain ⟨i,hi⟩ := h
  simp only [rowRead,← sq]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

def removeAxis (v x : κ → ℝ) := x - rowRead v x • v
def refreshAxis (v : κ → ℝ) (p : (κ → ℝ) × ℝ) := removeAxis v p.1 + p.2 • v
def axisMatrix (v : κ → ℝ) (i : κ) := appendReal (unitRow i - v i • v) (v i)

theorem axisMatrix_ortho (hv : rowRead v v = 1) : OrthoRows (axisMatrix v) := by
  classical
  intro i j
  change rowRead (axisMatrix v i) (axisMatrix v j) = _
  rw [axisMatrix,axisMatrix,rowRead_append,rowRead_sub,rowRead_unit,rowRead_scale,
    rowRead_symm v,rowRead_sub,rowRead_unit,rowRead_scale,hv]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,unitRow]
  rw [eq_comm (a := j)]
  ring

theorem refreshAxis_read (hv : rowRead v v = 1) (p : (κ → ℝ) × ℝ) :
    rowRead v (refreshAxis v p) = p.2 := by
  rw [refreshAxis,rowRead_line,removeAxis,rowRead_symm v,rowRead_sub,rowRead_scale,hv,
    rowRead_symm p.1]
  ring

theorem refreshAxis_preserving (hv : rowRead v v = 1) :
    MeasurePreserving (refreshAxis v) ((gaussianRows κ).prod standardG) (gaussianRows κ) := by
  have he : refreshAxis v = projectRows (axisMatrix v) := by
    funext p i
    change _ = rowRead (axisMatrix v i) (appendReal p.1 p.2)
    rw [axisMatrix,rowRead_append,rowRead_sub,rowRead_unit,rowRead_scale]
    simp only [refreshAxis,removeAxis,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  rw [← signInput_zero]
  exact projection_reference (axisMatrix_ortho hv)

theorem refreshAxis_integral (hv : rowRead v v = 1) {F : (κ → ℝ) → ℝ}
    (h : Integrable F (gaussianRows κ)) :
    (∫ x, F x ∂gaussianRows κ) = ∫ x, ∫ y, F (refreshAxis v (x,y)) ∂standardG ∂gaussianRows κ := by
  have hp := refreshAxis_preserving hv
  have he := integral_map hp.aemeasurable (f := F) (by rw [hp.map_eq];exact h.aestronglyMeasurable)
  rw [hp.map_eq] at he
  exact he.trans (integral_prod _ (hp.integrable_comp_of_integrable h))

end
end V8.RealModel
