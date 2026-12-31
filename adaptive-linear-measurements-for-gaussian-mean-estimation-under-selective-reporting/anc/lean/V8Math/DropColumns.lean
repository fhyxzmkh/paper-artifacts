import V8Math.DropVariance
import V8Math.ColumnTest

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype κ] {B : κ → ι → ℝ} {i j : ι}

def normalizedColumn (B : κ → ι → ℝ) (i : ι) :=
  (√(leverage B i))⁻¹ • readColumn B i
def columnDrop (B : κ → ι → ℝ) (i : ι) (x : κ → ℝ) :=
  scoreDrop (leverage B i) (axisArg B i x)
def centeredDrop (B : κ → ι → ℝ) (i : ι) (x : κ → ℝ) :=
  columnDrop B i x ^ 2 - dropMean (leverage B i)

theorem normalizedColumn_unit (hp : 0 < leverage B i) :
    rowRead (normalizedColumn B i) (normalizedColumn B i) = 1 := by
  have he : rowRead (readColumn B i) (readColumn B i) = leverage B i := gram_diag _ _
  rw [normalizedColumn,rowRead_scale,rowRead_symm (readColumn B i),rowRead_scale,he,
    ← mul_assoc,← sq,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

theorem normalizedColumn_cross (hi : 0 < leverage B i) (hj : 0 < leverage B j) :
    (rowRead (normalizedColumn B i) (normalizedColumn B j))^2 =
      (gramEntry B i j)^2/(leverage B i * leverage B j) := by
  rw [normalizedColumn,normalizedColumn,rowRead_scale,rowRead_symm (readColumn B i),
    rowRead_scale,rowRead_symm (readColumn B j),← gramEntry,mul_pow,mul_pow,inv_pow,inv_pow,
    Real.sq_sqrt hi.le,Real.sq_sqrt hj.le]
  field_simp

theorem normalizedColumn_read (hp : 0 < leverage B i) (x : κ → ℝ) :
    √(leverage B i)*rowRead (normalizedColumn B i) x = axisArg B i x := by
  rw [normalizedColumn,rowRead_scale,mul_inv_cancel_left₀ (Real.sqrt_pos_of_pos hp).ne']
  rfl

theorem columnDrop_cont (B : κ → ι → ℝ) (i : ι) : Continuous (columnDrop B i) :=
  (scoreDrop_cont _).comp (axisArg_cont _ _)

theorem columnDrop_null (hp : ¬ 0 < leverage B i) (x : κ → ℝ) : columnDrop B i x = 0 := by
  have hz := le_antisymm (not_lt.mp hp) (leverage_nonneg B i)
  have hv : readColumn B i = 0 := by
    by_contra h
    exact hp (lt_of_lt_of_eq (rowRead_pos h) (gram_diag B i))
  simp [columnDrop,hz,axisArg,hv,rowRead,scoreDrop,scoreKernel]

theorem centeredDrop_null (hp : ¬ 0 < leverage B i) (x : κ → ℝ) : centeredDrop B i x = 0 := by
  simp [centeredDrop,columnDrop_null hp,dropMean,le_antisymm (not_lt.mp hp) (leverage_nonneg B i)]

theorem columnDrop_square_lp (hl : leverage B i ≤ 1/2) :
    MemLp (fun x => columnDrop B i x ^ 2) 2 (gaussianRows κ) :=
  MemLp.of_bound ((columnDrop_cont B i).pow 2).aestronglyMeasurable 1 (ae_of_all _ fun x => by
    change ‖scoreDrop (leverage B i) (axisArg B i x) ^ 2‖ ≤ 1
    rw [norm_pow,Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (scoreDrop_bound hl _))

theorem columnDrop_square_mean (hl : leverage B i ≤ 1/2) :
    (∫ x, columnDrop B i x^2 ∂gaussianRows κ) = dropMean (leverage B i) := by
  by_cases hp : 0 < leverage B i
  · have h := preserved_integral (unit_axis_preserving (normalizedColumn_unit hp))
      (flatDrop_cont (leverage B i)).measurable
    rw [scoreDrop_second ⟨hp.le,hl⟩] at h
    simp only [flatDrop,normalizedColumn_read hp] at h
    exact h.symm
  · simp [columnDrop_null hp,dropMean,le_antisymm (not_lt.mp hp) (leverage_nonneg B i)]

theorem centeredDrop_read (hp : 0 < leverage B i) (x : κ → ℝ) :
    dropFluctuation (leverage B i) (rowRead (normalizedColumn B i) x) = centeredDrop B i x := by
  rw [dropFluctuation,flatDrop,normalizedColumn_read hp]
  rfl

end
end V8.RealModel
