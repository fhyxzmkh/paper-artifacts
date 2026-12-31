import V8Math.ScreenGridScanArithmetic
import V8Math.ScreenGridAverage
import V8Math.ScreenGridEnvelope

open MeasureTheory Set Real
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

structure RealMoments where
  mean : ℝ
  square : ℝ
  width : ℝ
  shifted : ℝ

def RealMoments.empty : RealMoments := ⟨0,0,0,0⟩

def RealMoments.merge (a b : RealMoments) : RealMoments :=
  ⟨a.mean+b.mean,a.square+b.square+2*a.width*b.shifted,a.width+b.width,a.shifted+b.shifted⟩

theorem RealMoments.empty_merge (x : RealMoments) : empty.merge x = x := by
  cases x
  simp [merge,empty]

theorem RealMoments.merge_empty (x : RealMoments) : x.merge empty = x := by
  cases x
  simp [merge,empty]

theorem RealMoments.merge_assoc (a b c : RealMoments) : (a.merge b).merge c = a.merge (b.merge c) := by
  cases a; cases b; cases c
  simp only [merge,RealMoments.mk.injEq]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

def MomentAccumulator.Encloses (a : MomentAccumulator) (b : RealMoments) : Prop :=
  (a.mean:ℝ) ≤ b.mean ∧ b.square ≤ (a.square:ℝ) ∧ b.width = (a.width:ℝ) ∧
    b.shifted ≤ (a.shifted:ℝ) ∧ 0 ≤ b.width

theorem MomentAccumulator.encloses_empty : empty.Encloses RealMoments.empty := by
  simp [Encloses,empty,RealMoments.empty]

theorem MomentAccumulator.Encloses.merge {a b : MomentAccumulator} {x y : RealMoments}
    (ha : a.Encloses x) (hb : b.Encloses y) : (a.merge b).Encloses (x.merge y) := by
  rcases ha with ⟨hm₁,hs₁,hw₁,hz₁,hx₀⟩
  rcases hb with ⟨hm₂,hs₂,hw₂,hz₂,hy₀⟩
  simp only [Encloses,MomentAccumulator.merge,RealMoments.merge,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  refine ⟨add_le_add hm₁ hm₂,?_,by rw [hw₁,hw₂],add_le_add hz₁ hz₂,add_nonneg hx₀ hy₀⟩
  rw [← hw₁]
  exact add_le_add (add_le_add hs₁ hs₂) (mul_le_mul_of_nonneg_left hz₂ (by positivity))

def actualGridCell (n k i v : ℕ) : RealMoments :=
  let a := (cellMassNumerator i:ℝ)/cellMassDenominator n
  let b := (cellMassNumerator (i+1):ℝ)/cellMassDenominator n
  let C := cappedCellCount (n:=n) k a b
  ⟨v*((∫ y, C y ∂uniformSample n)*momentScale),
    (v:ℝ)^2*((∫ y, (C y)^2 ∂uniformSample n)*(momentScale*gridDenominator)),
    v*((cellMassNumerator (i+1)-cellMassNumerator i:ℕ):ℝ),
    v*((cappedMoment (n-1) (k-1) 1 b-cappedMoment (n-1) (k-1) 1 a)*momentScale)⟩

theorem roundedGridCell_encloses {n k i : ℕ} (hk : 0 < k) (hkn : k ≤ n+1)
    (hu : cellMassNumerator (i+1) < cellMassDenominator (n+1)) (row : CellEndpoint) (v : ℕ) :
    ((roundedGridCell (n+1) k i row).atValue v).Encloses (actualGridCell (n+1) k i v) := by
  obtain ⟨hM,hZ,hS⟩ := rounded_cell_moment_bounds hk hkn hu row
  simp only [MomentAccumulator.Encloses,RoundedGridCell.atValue,actualGridCell,Int.cast_mul,
    Int.cast_pow,Int.cast_natCast,Nat.add_sub_cancel]
  refine ⟨mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _),mul_le_mul_of_nonneg_left hS (sq_nonneg _),
    rfl,mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg _),by positivity⟩

def scaledMean (k : ℕ) (s : RealMoments) : ℝ := s.mean/roundedMeanDenominator k

def scaledSecond (k : ℕ) (s : RealMoments) : ℝ :=
  s.square/((gridDenominator:ℝ)*(k*10^6)^2*momentScale)

def roundedMean (k : ℕ) (s : MomentAccumulator) : ℝ := (s.mean:ℝ)/roundedMeanDenominator k

def roundedSecond (k : ℕ) (s : MomentAccumulator) : ℝ :=
  (s.square:ℝ)/((gridDenominator:ℝ)*(k*10^6)^2*momentScale)

theorem roundedPair_upper {k : ℕ} {a b : MomentAccumulator} {x y : RealMoments} {ρ : ℝ}
    (ha : a.Encloses x) (hb : b.Encloses y) (hρ : 0 ≤ ρ) (ha₀ : 0 ≤ a.mean) (hb₀ : 0 ≤ b.mean) :
    ((scaledMean k x-scaledMean k y)^2+(1+ρ)*
      (scaledSecond k x-(scaledMean k x)^2+scaledSecond k y-(scaledMean k y)^2))/4 ≤
      ((1+ρ)*(roundedSecond k a+roundedSecond k b)-
        ρ*((roundedMean k a)^2+(roundedMean k b)^2)-2*roundedMean k a*roundedMean k b)/4 :=
  pair_rounded_moment_bound hρ
    (div_nonneg (by exact_mod_cast ha₀) (Nat.cast_nonneg _))
    (div_nonneg (by exact_mod_cast hb₀) (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right ha.1 (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right hb.1 (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right ha.2.1 (by positivity))
    (div_le_div_of_nonneg_right hb.2.1 (by positivity))

end ScreenGrid
end
end V8.RealModel