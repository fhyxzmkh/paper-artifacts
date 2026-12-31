import V8Math.ShiftGeometry

open Real
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Put the independent Gaussian coordinate at none. -/
def appendReal {α : Type} (x : α → ℝ) (g : ℝ) : Option α → ℝ
  | none => g
  | some i => x i

theorem rowRead_append (x y : ι → ℝ) (g h : ℝ) :
    rowRead (appendReal x g) (appendReal y h) = g*h + rowRead x y := by
  rw [rowRead,Fintype.sum_option]
  rfl

theorem rowRead_symm (x y : ι → ℝ) : rowRead x y = rowRead y x := by
  simp [rowRead,mul_comm]

theorem rowRead_sub (x y w : ι → ℝ) : rowRead (x-y) w = rowRead x w - rowRead y w := by
  simp [rowRead,sub_mul,Finset.sum_sub_distrib]

theorem rowRead_scale (s : ℝ) (x w : ι → ℝ) : rowRead (s • x) w = s * rowRead x w := by
  simp [rowRead,mul_assoc,Finset.mul_sum]

theorem rowRead_vector {b : κ → ι → ℝ} (ho : OrthoRows b) :
    rowRead (shiftVector b) (shiftVector b) = shiftPower b := by
  simpa only [rowRead,sq] using shiftVector_norm ho

/-- The observable rows remove the common correlation by a rank-one correction.
    This construction also applies when the original space has rank zero. -/
def zRows (b : κ → ι → ℝ) (j : κ) : Option ι → ℝ :=
  appendReal (b j - (shrink b * shiftSlope b j) • shiftVector b) (atten b * shiftSlope b j)

def hRow (b : κ → ι → ℝ) : Option ι → ℝ :=
  appendReal ((-atten b) • shiftVector b) (atten b)

def jointRows (b : κ → ι → ℝ) : Option κ → Option ι → ℝ
  | none => hRow b
  | some j => zRows b j

theorem zRows_ortho {b : κ → ι → ℝ} (ho : OrthoRows b) : OrthoRows (zRows b) := by
  classical
  intro j k
  change rowRead (zRows b j) (zRows b k) = _
  have h (l : κ) : rowRead (shiftVector b) (b l) = shiftSlope b l := shiftVector_inner ho l
  rw [zRows,zRows,rowRead_append,rowRead_sub,rowRead_scale,rowRead_symm (b j),
    rowRead_sub,rowRead_scale,h,rowRead_symm (shiftVector b),rowRead_sub,rowRead_scale,
    rowRead_vector ho,rowRead_symm (b k) (shiftVector b),h,rowRead_symm (b k) (b j)]
  have e : rowRead (b j) (b k) = (if j=k then 1 else 0) := ho j k
  rw [e]
  linear_combination (shiftSlope b j * shiftSlope b k) * shrink_orthogonal b

theorem hRow_norm {b : κ → ι → ℝ} (ho : OrthoRows b) : rowRead (hRow b) (hRow b) = 1 := by
  rw [hRow,rowRead_append,rowRead_scale,rowRead_symm (shiftVector b),rowRead_scale,
    rowRead_vector ho]
  linear_combination atten_eq b

theorem zRows_hRow {b : κ → ι → ℝ} (ho : OrthoRows b) (j : κ) :
    rowRead (zRows b j) (hRow b) = 0 := by
  have h : rowRead (shiftVector b) (b j) = shiftSlope b j := shiftVector_inner ho j
  rw [zRows,hRow,rowRead_append,rowRead_symm _ ((-atten b) • shiftVector b),rowRead_scale,
    rowRead_symm (shiftVector b),rowRead_sub,rowRead_scale,rowRead_vector ho,
    rowRead_symm (b j),h]
  linear_combination (atten b * shiftSlope b j) * shrink_power b

theorem jointRows_ortho {b : κ → ι → ℝ} (ho : OrthoRows b) : OrthoRows (jointRows b) := by
  classical
  intro j k
  change rowRead (jointRows b j) (jointRows b k) = _
  cases j with
  | none =>
    cases k with
    | none => simpa [jointRows] using hRow_norm ho
    | some k => rw [rowRead_symm]; simpa [jointRows] using zRows_hRow ho k
  | some j =>
    cases k with
    | none => simpa [jointRows] using zRows_hRow ho j
    | some k =>
      have e : rowRead (zRows b j) (zRows b k) = (if j = k then 1 else 0) := zRows_ortho ho j k
      simpa [jointRows] using e

end
end V8.RealModel
