import V8Math.JointRows
import V8Math.FixedBasis

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def observeRows (b : κ → ι → ℝ) (y : ι → ℝ) (j : κ) := rowRead (b j) y
def zValue (b : κ → ι → ℝ) (x : ι → ℝ) (g : ℝ) := observeRows (zRows b) (appendReal x g)
def hValue (b : κ → ι → ℝ) (x : ι → ℝ) (g : ℝ) := rowRead (hRow b) (appendReal x g)

def zShrink (b : κ → ι → ℝ) (y : κ → ℝ) (j : κ) :=
  y j - shrink b * shiftSlope b j * rowRead (shiftSlope b) y

def zExpand (b : κ → ι → ℝ) (z : κ → ℝ) (j : κ) :=
  z j + (shrink b/atten b) * shiftSlope b j * rowRead (shiftSlope b) z

theorem zShrink_slope (b : κ → ι → ℝ) (y : κ → ℝ) :
    rowRead (shiftSlope b) (zShrink b y) = atten b * rowRead (shiftSlope b) y := by
  have eq (j : κ) : shiftSlope b j * zShrink b y j =
      shiftSlope b j * y j - (shrink b * rowRead (shiftSlope b) y) * shiftSlope b j^2 := by
    unfold zShrink
    ring
  rw [rowRead]
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  change rowRead (shiftSlope b) y - _ * shiftPower b = _
  linear_combination -rowRead (shiftSlope b) y * shrink_power b

theorem zExpand_zShrink (b : κ → ι → ℝ) (y : κ → ℝ) :
    zExpand b (zShrink b y) = y := by
  have := atten_pos b
  funext j
  rw [zExpand,zShrink_slope,zShrink]
  field_simp
  ring

omit [Fintype κ] in
theorem observeRows_shift (b : κ → ι → ℝ) (x : ι → ℝ) (g : ℝ) (j : κ) :
    observeRows b (commonShift g x) j = rowRead (b j) x + g * shiftSlope b j := by
  simp only [observeRows,commonShift,shiftSlope,rowRead,mul_add,Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem observeRows_shift_slope (b : κ → ι → ℝ) (x : ι → ℝ) (g : ℝ) :
    rowRead (shiftSlope b) (observeRows b (commonShift g x)) =
      rowRead (shiftVector b) x + g*shiftPower b := by
  rw [shiftVector,rowRead_mix]
  simp only [rowRead,observeRows_shift,mul_add,Finset.sum_add_distrib,shiftPower,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem zValue_eq (b : κ → ι → ℝ) (x : ι → ℝ) (g : ℝ) :
    zValue b x g = zShrink b (observeRows b (commonShift g x)) := by
  funext j
  rw [zValue,observeRows,zRows,rowRead_append,rowRead_sub,rowRead_scale,
    zShrink,observeRows_shift_slope,observeRows_shift]
  linear_combination (shiftSlope b j*g)*shrink_power b

theorem zValue_recovers (b : κ → ι → ℝ) (x : ι → ℝ) (g : ℝ) :
    zExpand b (zValue b x g) = observeRows b (commonShift g x) := by
  rw [zValue_eq,zExpand_zShrink]

theorem hValue_eq (b : κ → ι → ℝ) (x : ι → ℝ) (g : ℝ) :
    hValue b x g = atten b * (g - rowRead (shiftVector b) x) := by
  rw [hValue,hRow,rowRead_append,rowRead_scale]
  ring

theorem rotation_recovers_G (b : κ → ι → ℝ) (x : ι → ℝ) (g : ℝ) :
    atten b * (hValue b x g + rowRead (shiftSlope b) (zValue b x g)) = g := by
  rw [zValue_eq,zShrink_slope,observeRows_shift_slope,hValue_eq]
  linear_combination g * atten_eq b

end
end V8.RealModel
