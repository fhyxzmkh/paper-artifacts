import V8Math.SequentialResidual
import V8Math.RowBasis

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {n : ℕ}

theorem SilentAt.span {B : J → I → ℝ} {x : I → ℝ} (h : SilentAt B x) (w : J → ℝ) :
    rowRead (rowMix B w) x = 0 := by
  rw [rowRead_mix]
  have he : (fun j => rowRead (B j) x) = (fun _ => 0) := funext h
  rw [he]
  simp [rowRead]

theorem SilentAt.transfer {B : J → I → ℝ} {C : K → I → ℝ} (he : SameRowSpace B C)
    {x : I → ℝ} (h : SilentAt B x) : SilentAt C x := by
  intro i
  have hm : C i ∈ Set.range (rowMix B) := by
    rw [show Set.range (rowMix B) = Set.range (rowMix C) from he]
    exact row_mem_mix C i
  obtain ⟨w,hw⟩ := hm
  rw [← hw]
  exact h.span w

theorem residualMap_dot {B : Fin n → I → ℝ} {C : K → I → ℝ}
    (he : SameRowSpace B C) (ho : OrthoRows C) (x : I → ℝ) (i : I) :
    residualMap B x i = rowRead (leftoverRow C i) x := by
  have h := residualMap_spec B
  have hv := (h.silent x).transfer he
  have hs : SilentAt C (leftoverRow C i) := fun j =>
    (rowRead_symm _ _).trans (leftover_orthogonal ho i j)
  have hf := h.fix _ (hs.transfer (B := C) (C := B) (Eq.symm he))
  calc
    residualMap B x i = rowRead (leftoverRow C i) (residualMap B x) := by
      rw [leftoverRow,rowRead_sub,rowRead_unit,hv.span,sub_zero]
    _ = _ := by rw [← h.symmetric,hf]

theorem residualMap_unit {B : Fin n → I → ℝ} {C : K → I → ℝ}
    (he : SameRowSpace B C) (ho : OrthoRows C) (i : I) :
    residualMap B (unitRow i) = leftoverRow C i := by
  funext j
  rw [← rowRead_unit j (residualMap B (unitRow i)),← (residualMap_spec B).symmetric,
    rowRead_symm, rowRead_unit,residualMap_dot he ho,rowRead_symm,rowRead_unit]

theorem redraw_coordinate {B : Fin n → I → ℝ} {C : K → I → ℝ}
    (he : SameRowSpace B C) (ho : OrthoRows C) (i : I) (x y : I → ℝ) :
    redraw B x y i = rowRead (rowMix C (readColumn C i)) x+rowRead (leftoverRow C i) y := by
  rw [redraw,Pi.add_apply,residualMap_dot he ho,rowRead_snd_sub]
  unfold leftoverRow
  rw [rowRead_sub,rowRead_sub,rowRead_unit,rowRead_unit]
  ring

theorem redraw_formula {B : Fin n → I → ℝ} (ho : OrthoRows B) (x y : I → ℝ) :
    redraw B x y = rowMix B (observeRows B x) + (y-rowMix B (observeRows B y)) := by
  funext i
  rw [redraw_coordinate (C := B) rfl ho,leftoverRow,rowRead_sub,rowRead_unit,
    rowRead_mix,rowRead_mix]
  simp only [Pi.add_apply,Pi.sub_apply,rowMix,observeRows,rowRead,readColumn]
  simp only [mul_comm (B _ i)]

end
end V8.RealModel
