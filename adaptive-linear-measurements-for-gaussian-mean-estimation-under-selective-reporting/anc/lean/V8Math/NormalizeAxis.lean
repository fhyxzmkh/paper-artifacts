import V8Math.AxisRefresh
import V8Math.UnitTilt

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I]

def normRow (a : I → ℝ) := √(rowRead a a)
def axisOf (a : I → ℝ) := (normRow a)⁻¹ • a

theorem rowRead_snd_add (w a b : I → ℝ) :
    rowRead w (a+b) = rowRead w a + rowRead w b := by
  rw [rowRead_symm,rowRead_add,rowRead_symm a,rowRead_symm b]

theorem rowRead_snd_sub (w a b : I → ℝ) :
    rowRead w (a-b) = rowRead w a - rowRead w b := by
  rw [rowRead_symm,rowRead_sub,rowRead_symm a,rowRead_symm b]

theorem rowRead_snd_scale (w : I → ℝ) (s : ℝ) (v : I → ℝ) :
    rowRead w (s • v) = s*rowRead w v := by
  rw [rowRead_symm,rowRead_scale,rowRead_symm v]

theorem normRow_sq (a : I → ℝ) : normRow a^2 = rowRead a a := by
  have h : 0 ≤ rowRead a a := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact Real.sq_sqrt h

theorem normRow_pos {a : I → ℝ} (ha : a ≠ 0) : 0 < normRow a :=
  Real.sqrt_pos.mpr (rowRead_pos ha)

theorem axisOf_zero : axisOf (0 : I → ℝ) = 0 := smul_zero _

theorem axisOf_unit {a : I → ℝ} (ha : a ≠ 0) :
    rowRead (axisOf a) (axisOf a) = 1 := by
  rw [axisOf,rowRead_scale,rowRead_snd_scale,← normRow_sq]
  have h := normRow_pos ha
  field_simp

theorem axisOf_recover (a : I → ℝ) : normRow a • axisOf a = a := by
  by_cases ha : a = 0
  · rw [ha,axisOf_zero,smul_zero]
  · rw [axisOf,smul_smul,mul_inv_cancel₀ (normRow_pos ha).ne',one_smul]

theorem axisOf_perp (a y : I → ℝ) : rowRead a (removeAxis (axisOf a) y) = 0 := by
  by_cases ha : a = 0
  · simp [ha,rowRead]
  · conv_lhs => arg 1;rw [← axisOf_recover a]
    rw [rowRead_scale,removeAxis,rowRead_snd_sub,rowRead_snd_scale,axisOf_unit ha]
    ring

theorem axisOf_meas : Measurable (axisOf (I := I)) := by
  apply Measurable.of_eval
  intro i
  simp only [axisOf,normRow,rowRead,Pi.smul_apply,smul_eq_mul]
  fun_prop

theorem removeAxis_meas :
    Measurable (fun p : (I → ℝ) × (I → ℝ) => removeAxis p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  simp only [removeAxis,rowRead,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  fun_prop

def exchangeAxis (a : I → ℝ) (p : (I → ℝ) × (I → ℝ)) :=
  refreshAxis (axisOf a) (p.1,rowRead (axisOf a) p.2)

theorem exchangeAxis_law (a : I → ℝ) :
    MeasurePreserving (exchangeAxis a) ((gaussianRows I).prod (gaussianRows I))
      (gaussianRows I) := by
  by_cases ha : a = 0
  · have he : exchangeAxis a = Prod.fst := by
      funext p
      simp only [exchangeAxis,ha,axisOf_zero,refreshAxis,removeAxis,smul_zero,sub_zero,add_zero]
    rw [he]
    exact measurePreserving_fst
  · exact (refreshAxis_preserving (axisOf_unit ha)).comp
      ((MeasurePreserving.id _).prod (unit_axis_preserving (axisOf_unit ha)))

end
end V8.RealModel
