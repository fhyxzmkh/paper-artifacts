import V8Math.ScreenGridDiagonal
import V8Math.ScreenGridCells

open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

def gridDenominator : ℕ := rowsPerGrid^2

structure RoundedGridCell where
  lower : ℕ
  upper : ℕ
  width : ℕ
  meanLower : ℤ
  shiftedUpper : ℤ
  squareUpper : ℤ
  deriving DecidableEq

def roundedGridCell (n k i : ℕ) (row : CellEndpoint) : RoundedGridCell :=
  let u := cellMassNumerator i
  let v := cellMassNumerator (i+1)
  let d := cellMassDenominator n
  let Wa := cappRange n k 1 u d
  let Wb := cappRange n k 1 v d
  let Ta := cappRange n k 2 u d
  let Tb := cappRange n k 2 v d
  let Za := cappRange (n-1) (k-1) 1 u d
  let Zb := cappRange (n-1) (k-1) 1 v d
  ⟨row.lower,row.upper,v-u,Wb.lower-Wa.upper,Zb.upper-Za.lower,
    gridDenominator*(Tb.upper-Ta.lower)-2*u*(Zb.lower-Za.upper)⟩

theorem rounded_cell_moment_bounds {n k i : ℕ} (hk : 0 < k) (hkn : k ≤ n+1)
    (hu : cellMassNumerator (i+1) < cellMassDenominator (n+1)) (row : CellEndpoint) :
    let a := (cellMassNumerator i:ℝ)/cellMassDenominator (n+1)
    let b := (cellMassNumerator (i+1):ℝ)/cellMassDenominator (n+1)
    let C := cappedCellCount (n:=n+1) k a b
    let cert := roundedGridCell (n+1) k i row
    (cert.meanLower:ℝ) ≤ (∫ y, C y ∂uniformSample (n+1))*momentScale ∧
    (cappedMoment n (k-1) 1 b-cappedMoment n (k-1) 1 a)*momentScale ≤ (cert.shiftedUpper:ℝ) ∧
    (∫ y, (C y)^2 ∂uniformSample (n+1))*(momentScale*gridDenominator) ≤ (cert.squareUpper:ℝ) := by
  let a := (cellMassNumerator i:ℝ)/cellMassDenominator (n+1)
  let b := (cellMassNumerator (i+1):ℝ)/cellMassDenominator (n+1)
  let cert := roundedGridCell (n+1) k i row
  have hn : cellMassNumerator i ≤ cellMassNumerator (i+1) :=
    Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left i.le_succ 2)
  have hd : 0 < (cellMassDenominator (n+1):ℝ) :=
    by exact_mod_cast (Nat.zero_le _).trans_lt hu
  have hGa : 0 < (gridDenominator:ℝ) :=
    by exact_mod_cast (show 0 < gridDenominator by decide)
  have ha : a ∈ Icc 0 1 := ⟨by positivity,(div_le_one hd).2
    (by exact_mod_cast hn.trans (Nat.le_of_lt hu))⟩
  have hb : b ∈ Icc 0 1 := ⟨by positivity,(div_le_one hd).2 (by exact_mod_cast hu.le)⟩
  have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast hn) hd.le
  have hW₁ := cappRange_sound (j:=1) (hn.trans_lt hu) (hkn.trans (n+1).le_succ)
  have hW₂ := cappRange_sound (j:=1) hu (hkn.trans (n+1).le_succ)
  have hT₁ := cappRange_sound (j:=2) (hn.trans_lt hu) (hkn.trans (n+1).le_succ)
  have hT₂ := cappRange_sound (j:=2) hu (hkn.trans (n+1).le_succ)
  have hZ₁ := cappRange_sound (j:=1) (hn.trans_lt hu) ((Nat.sub_le k 1).trans hkn)
  have hZ₂ := cappRange_sound (j:=1) hu ((Nat.sub_le k 1).trans hkn)
  change MomentRange.Holds _ (cappedMoment (n+1) k 1 a) at hW₁
  change MomentRange.Holds _ (cappedMoment (n+1) k 1 b) at hW₂
  change MomentRange.Holds _ (cappedMoment (n+1) k 2 a) at hT₁
  change MomentRange.Holds _ (cappedMoment (n+1) k 2 b) at hT₂
  change MomentRange.Holds _ (cappedMoment n (k-1) 1 a) at hZ₁
  change MomentRange.Holds _ (cappedMoment n (k-1) 1 b) at hZ₂
  change (cert.meanLower:ℝ) ≤ _ ∧ _ ≤ (cert.shiftedUpper:ℝ) ∧ _ ≤ (cert.squareUpper:ℝ)
  refine ⟨?_,?_,?_⟩
  · rw [cappedCellCount_integral ha hb]
    simpa only [cert,roundedGridCell,Int.cast_sub,sub_mul] using sub_le_sub hW₂.1 hW₁.2
  · simpa only [cert,roundedGridCell,Nat.add_sub_cancel,Int.cast_sub,sub_mul]
      using sub_le_sub hZ₂.2 hZ₁.1
  · rw [square_cappedCellCount_integral hk ha hb hab]
    have hT := mul_le_mul_of_nonneg_left (sub_le_sub hT₂.2 hT₁.1) hGa.le
    have hZ := mul_le_mul_of_nonneg_left (sub_le_sub hZ₂.1 hZ₁.2)
      (show 0 ≤ 2*(cellMassNumerator i:ℝ) by positivity)
    have he : (n+1:ℝ)*a*(gridDenominator:ℝ) = cellMassNumerator i := by
      unfold a cellMassDenominator gridDenominator
      push_cast
      have hnGrid : (rowsPerGrid:ℝ) ≠ 0 := by norm_num [rowsPerGrid]
      field_simp [hnGrid]
    simp only [cert,roundedGridCell,Nat.add_sub_cancel,Int.cast_sub,Int.cast_mul,
      Int.cast_natCast,Int.cast_ofNat]
    linear_combination hT + hZ - 2*(cappedMoment n (k-1) 1 b-cappedMoment n (k-1) 1 a)*
      (momentScale:ℝ)*he

structure MomentAccumulator where
  mean : ℤ
  square : ℤ
  width : ℤ
  shifted : ℤ
  deriving DecidableEq

def MomentAccumulator.empty : MomentAccumulator := ⟨0,0,0,0⟩

def MomentAccumulator.merge (a b : MomentAccumulator) : MomentAccumulator :=
  ⟨a.mean+b.mean,a.square+b.square+2*a.width*b.shifted,a.width+b.width,a.shifted+b.shifted⟩

theorem MomentAccumulator.merge_assoc (a b c : MomentAccumulator) :
    (a.merge b).merge c = a.merge (b.merge c) := by
  cases a; cases b; cases c
  simp only [merge,MomentAccumulator.mk.injEq]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

def RoundedGridCell.atValue (c : RoundedGridCell) (v : ℕ) : MomentAccumulator :=
  ⟨v*c.meanLower,(v:ℤ)^2*c.squareUpper,v*c.width,v*c.shiftedUpper⟩

end ScreenGrid
end
end V8.RealModel