import V8Math.ProjectionExistence

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def unitRow (i : ι) : ι → ℝ := by
  classical
  exact fun k => if i = k then 1 else 0

def readColumn (B : κ → ι → ℝ) (i : ι) (j : κ) := B j i
def leftoverRow (B : κ → ι → ℝ) (i : ι) := unitRow i - rowMix B (readColumn B i)
def leftoverSd (B : κ → ι → ℝ) (i : ι) := √(1 - leverage B i)
def residualRow (B : κ → ι → ℝ) (i : ι) :=
  (leftoverSd B i)⁻¹ • leftoverRow B i

def augmentedRows (B : κ → ι → ℝ) (i : ι) : Option κ → ι → ℝ
  | none => residualRow B i
  | some j => B j

theorem rowRead_unit (i : ι) (y : ι → ℝ) : rowRead (unitRow i) y = y i := by
  classical
  simp [rowRead,unitRow]

theorem leftover_orthogonal {B : κ → ι → ℝ} (ho : OrthoRows B) (i : ι) (k : κ) :
    rowRead (leftoverRow B i) (B k) = 0 := by
  classical
  rw [leftoverRow,rowRead_sub,rowRead_unit,rowRead_mix]
  unfold OrthoRows at ho
  simp [rowRead,ho,readColumn]

theorem leftover_norm {B : κ → ι → ℝ} (ho : OrthoRows B) (i : ι) :
    rowRead (leftoverRow B i) (leftoverRow B i) = 1 - leverage B i := by
  have he (j : κ) : rowRead (B j) (leftoverRow B i) = 0 :=
    (rowRead_symm _ _).trans (leftover_orthogonal ho _ _)
  nth_rw 1 [leftoverRow]
  rw [rowRead_sub,rowRead_unit,rowRead_mix]
  simp_rw [he]
  classical
  simp [rowRead,leftoverRow,unitRow,readColumn,leverage,rowMix,sq]

omit [Fintype ι] in
theorem leftoverSd_pos {B : κ → ι → ℝ} {i : ι} (hi : leverage B i < 1) :
    0 < leftoverSd B i := Real.sqrt_pos_of_pos (sub_pos.mpr hi)

theorem residualRow_norm {B : κ → ι → ℝ} (ho : OrthoRows B) {i : ι}
    (hi : leverage B i < 1) : rowRead (residualRow B i) (residualRow B i) = 1 := by
  rw [residualRow,rowRead_scale,rowRead_symm (leftoverRow B i),rowRead_scale,
    leftover_norm ho,← mul_assoc,← sq,inv_pow,leftoverSd,Real.sq_sqrt (sub_nonneg.mpr hi.le),
    inv_mul_cancel₀ (sub_pos.mpr hi).ne']

theorem augmentedRows_ortho {B : κ → ι → ℝ} (ho : OrthoRows B) {i : ι}
    (hi : leverage B i < 1) : OrthoRows (augmentedRows B i) := by
  classical
  have h (j : κ) : rowRead (residualRow B i) (B j) = 0 := by
    rw [residualRow,rowRead_scale,leftover_orthogonal ho,mul_zero]
  intro j k
  change rowRead (augmentedRows B i j) (augmentedRows B i k) = _
  cases j with
  | none =>
    cases k with
    | none => simpa [augmentedRows] using residualRow_norm ho hi
    | some k => simpa [augmentedRows] using h k
  | some j =>
    cases k with
    | none => rw [rowRead_symm]; simpa [augmentedRows] using h j
    | some k =>
      have he : rowRead (B j) (B k) = (if j=k then 1 else 0) := ho j k
      simpa [augmentedRows] using he

theorem coordinate_recovery {B : κ → ι → ℝ} {i : ι} (hi : leverage B i < 1) (y : ι → ℝ) :
    rowRead (readColumn B i) (observeRows B y) + leftoverSd B i * rowRead (residualRow B i) y =
      y i := by
  rw [residualRow,rowRead_scale,mul_inv_cancel_left₀ (leftoverSd_pos hi).ne',leftoverRow,
    rowRead_sub,rowRead_unit,rowRead_mix]
  unfold observeRows
  ring

theorem gaussian_residual_independent {B : κ → ι → ℝ} (ho : OrthoRows B) {i : ι}
    (hi : leverage B i < 1) :
    MeasurePreserving (fun y => (observeRows B y,rowRead (residualRow B i) y))
      (gaussianRows ι) ((gaussianRows κ).prod standardG) := by
  have h := (splitRow_preserving κ).comp (gaussianRows_preserving (augmentedRows_ortho ho hi))
  have eq : splitRow κ ∘ observeRows (augmentedRows B i) =
      fun y => (observeRows B y,rowRead (residualRow B i) y) := by
    funext y
    exact Prod.ext (funext fun _ => rfl) rfl
  rw [eq] at h
  exact h

end
end V8.RealModel
