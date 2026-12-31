import V8Math.RedrawCoordinate

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {B : J → I → ℝ}

structure OrthoBlock (B : J → I → ℝ) : Prop where
  row : ∀ j, B j = 0 ∨ rowRead (B j) (B j) = 1
  perp : ∀ j k, j ≠ k → rowRead (B j) (B k) = 0

omit [Fintype J] in
theorem OrthoRows.block (h : OrthoRows B) : OrthoBlock B := by
  classical
  exact ⟨fun j => Or.inr ((h j j).trans (ite_eq_left rfl)),
    fun j k hk => (h j k).trans (ite_eq_right hk)⟩

def spanPart (B : J → I → ℝ) (x : I → ℝ) := rowMix B (observeRows B x)
def projectionRow (B : J → I → ℝ) (i : I) := rowMix B (readColumn B i)

theorem spanPart_inner (B : J → I → ℝ) (x y : I → ℝ) :
    rowRead (spanPart B x) y = rowRead (observeRows B x) (observeRows B y) :=
  rowRead_mix _ _ _

theorem spanPart_symm (B : J → I → ℝ) (x y : I → ℝ) :
    rowRead (spanPart B x) y = rowRead x (spanPart B y) := by
  rw [rowRead_symm x,spanPart_inner,spanPart_inner,rowRead_symm]

theorem spanPart_unit (B : J → I → ℝ) (i : I) :
    spanPart B (unitRow i) = projectionRow B i := by
  have e : observeRows B (unitRow i) = readColumn B i := by
    funext j
    rw [observeRows,rowRead_symm,rowRead_unit,readColumn]
  rw [spanPart,e,projectionRow]

theorem spanPart_read (B : J → I → ℝ) (i : I) (x : I → ℝ) :
    spanPart B x i = rowRead (projectionRow B i) x := by
  rw [← spanPart_unit,spanPart_symm,rowRead_unit]

omit [Fintype I] in
theorem projectionRow_diag (B : J → I → ℝ) (i : I) : projectionRow B i i = leverage B i := by
  simp only [projectionRow,rowMix,readColumn,leverage,sq]

namespace OrthoBlock

theorem reads (h : OrthoBlock B) (j : J) (x : I → ℝ) :
    rowRead (B j) (spanPart B x) = rowRead (B j) x := by
  classical
  rw [rowRead_symm,spanPart_inner,rowRead]
  rw [Finset.sum_eq_single j]
  · simp only [observeRows]
    rcases h.row j with hz|hu
    · simp [hz,rowRead]
    · rw [hu,mul_one]
  · intro k _ hk
    rw [observeRows,observeRows,h.perp k j hk,mul_zero]
  · simp

theorem projector (h : OrthoBlock B) : NullProjector B (fun x => x-spanPart B x) := by
  constructor
  · intro x y
    rw [rowRead_sub,rowRead_snd_sub,spanPart_symm]
  · intro x j
    rw [rowRead_snd_sub,h.reads,sub_self]
  · intro x hx
    have he : observeRows B x = 0 := funext hx
    funext i
    simp [spanPart,he,rowMix]

theorem spanPart_idem (h : OrthoBlock B) (x : I → ℝ) :
    spanPart B (spanPart B x) = spanPart B x :=
  congrArg (rowMix B) (funext fun j => h.reads j x)

theorem projection_norm (h : OrthoBlock B) (i : I) :
    rowRead (projectionRow B i) (projectionRow B i) = leverage B i := by
  rw [← spanPart_unit,spanPart_symm,h.spanPart_idem,rowRead_unit,spanPart_unit,projectionRow_diag]

theorem leftover_norm (h : OrthoBlock B) (i : I) :
    rowRead (leftoverRow B i) (leftoverRow B i) = 1-leverage B i := by
  classical
  change rowRead (unitRow i - projectionRow B i) (unitRow i - projectionRow B i) = _
  rw [rowRead_sub,rowRead_snd_sub,rowRead_snd_sub,h.projection_norm,
    rowRead_symm (projectionRow B i),rowRead_unit,rowRead_unit,projectionRow_diag]
  simp [unitRow]

theorem leverage_bound (h : OrthoBlock B) (i : I) : leverage B i ≤ 1 := by
  have he := (normRow_sq (leftoverRow B i)).trans (h.leftover_norm i)
  exact sub_nonneg.mp (he ▸ sq_nonneg _)

theorem trace_bound (h : OrthoBlock B) :
    (∑ i, leverage B i) ≤ Fintype.card J := by
  unfold leverage
  rw [Finset.sum_comm]
  have hv (j : J) : (∑ i, B j i^2) ≤ 1 := by
    rcases h.row j with hz|hu
    · simp [hz]
    · simpa only [rowRead,sq] using hu.le
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hv j))

theorem residual {n : ℕ} {A : Fin n → I → ℝ} (h : OrthoBlock A) (x : I → ℝ) :
    residualMap A x = x-spanPart A x :=
  congrFun ((residualMap_spec A).unique h.projector) x

end OrthoBlock

end
end V8.RealModel
