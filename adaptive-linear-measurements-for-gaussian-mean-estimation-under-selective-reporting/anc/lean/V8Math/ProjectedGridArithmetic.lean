import V8Math.QuadGrid
import Mathlib.Data.Nat.Sqrt

open Real
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 280000

namespace V8.RealModel.QuadCheck
noncomputable section

/-- Outward-rounded reciprocal on the existing 10^-100 grid. The correctness theorem
applies when the lower endpoint is strictly positive. -/
def Box.recip (a : Box) : Box :=
  ⟨(S:ℤ)^2/a.hi, -(-(S:ℤ)^2/a.lo)⟩

def Box.div (a b : Box) : Box := a*b.recip

/-- Outward-rounded square root of a nonnegative value in a grid interval. -/
def Box.sqrt (a : Box) : Box :=
  ⟨Nat.sqrt (a.lo*(S:ℤ)).toNat, Nat.sqrt (a.hi*(S:ℤ)).toNat+1⟩

private theorem floor_int (n d : ℤ) (hd : 0 < d) :
    ((n/d:ℤ):ℝ) ≤ (n:ℝ)/(d:ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<(d:ℝ))]
  exact_mod_cast Int.ediv_mul_le n hd.ne'

private theorem ceil_int (n d : ℤ) (hd : 0 < d) :
    (n:ℝ)/(d:ℝ) ≤ ((-(-n/d):ℤ):ℝ) := by
  rw [Int.cast_neg,le_neg,← neg_div,← Int.cast_neg]
  exact floor_int (-n) d hd

private theorem projected_recip_scaled {a : Box} {x : ℝ} (g : ℕ) (hg : 0 < (g:ℝ))
    (h : (a.lo:ℝ) ≤ x*g ∧ x*g ≤ a.hi) (ha : 0 < a.lo) :
    (((g:ℤ)^2/a.hi : ℤ):ℝ) ≤ x⁻¹*g ∧ x⁻¹*g ≤ ((-(-(g:ℤ)^2/a.lo):ℤ):ℝ) := by
  have hl : (0:ℝ) < a.lo := by exact_mod_cast ha
  have hh : (0:ℝ) < a.hi := hl.trans_le (h.1.trans h.2)
  have hh' : 0 < a.hi := by exact_mod_cast hh
  have hx : 0 < x := pos_of_mul_pos_left (hl.trans_le h.1) hg.le
  have hInv : 0 ≤ x⁻¹ := inv_nonneg.mpr hx.le
  have hb₀ : ((g:ℝ)^2)/(a.hi:ℝ) ≤ x⁻¹*g := by
    apply (div_le_iff₀ hh).mpr
    calc
      _ = x⁻¹*(x*g)*g := by field_simp [hx.ne']
      _ ≤ x⁻¹*(a.hi:ℝ)*g :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.2 hInv) hg.le
      _ = _ := by ring
  have hb₁ : x⁻¹*g ≤ ((g:ℝ)^2)/(a.lo:ℝ) := by
    apply (le_div_iff₀ hl).mpr
    calc
      _ = x⁻¹*(a.lo:ℝ)*g := by ring
      _ ≤ x⁻¹*(x*g)*g :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.1 hInv) hg.le
      _ = _ := by field_simp [hx.ne']
  have hfloor := floor_int ((g:ℤ)^2) a.hi hh'
  have hceil := ceil_int ((g:ℤ)^2) a.lo ha
  rw [Int.cast_pow,Int.cast_natCast] at hfloor hceil
  exact ⟨hfloor.trans hb₀,hb₁.trans hceil⟩

theorem Box.Holds.recip {a : Box} {x : ℝ} (h : a.Holds x) (ha : 0 < a.lo) :
    a.recip.Holds x⁻¹ :=
  projected_recip_scaled S grid_pos h ha

theorem Box.Holds.div {a b : Box} {x y : ℝ}
    (h : a.Holds x) (k : b.Holds y) (hb : 0 < b.lo) : (a.div b).Holds (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul (k.recip hb)

theorem Box.Holds.sqrt {a : Box} {x : ℝ} (h : a.Holds x) (hx : 0 ≤ x) :
    a.sqrt.Holds (√x) := by
  let lo := (a.lo*(S:ℤ)).toNat
  let hi := (a.hi*(S:ℤ)).toNat
  have hReal : 0 ≤ √x*(S:ℝ) := mul_nonneg (sqrt_nonneg _) grid_pos.le
  have hSq : (√x*(S:ℝ))^2 = x*(S:ℝ)^2 := by rw [mul_pow,sq_sqrt hx]
  have hD₀ : (lo:ℝ) ≤ x*(S:ℝ)^2 := by
    by_cases hL : 0 ≤ a.lo*(S:ℤ)
    · have hA := mul_le_mul_of_nonneg_right h.1 grid_pos.le
      have hCast : (lo:ℝ) = (a.lo:ℝ)*(S:ℝ) := by
        have hCastInt : (lo:ℤ) = a.lo*(S:ℤ) := Int.toNat_of_nonneg hL
        exact_mod_cast hCastInt
      rw [hCast,pow_two,← mul_assoc]
      exact hA
    · have hz : lo = 0 := Int.toNat_of_nonpos (lt_of_not_ge hL).le
      rw [hz,Nat.cast_zero]
      exact mul_nonneg hx (sq_nonneg _)
  have hD₁ : x*(S:ℝ)^2 ≤ (hi:ℝ) := by
    have hH : 0 ≤ a.hi*(S:ℤ) := mul_nonneg
      (by exact_mod_cast (mul_nonneg hx grid_pos.le).trans h.2 : 0 ≤ a.hi) (by positivity)
    have hA := mul_le_mul_of_nonneg_right h.2 grid_pos.le
    have hCast : (hi:ℝ) = (a.hi:ℝ)*(S:ℝ) := by
      have hCastInt : (hi:ℤ) = a.hi*(S:ℤ) := Int.toNat_of_nonneg hH
      exact_mod_cast hCastInt
    rw [hCast,pow_two,← mul_assoc]
    exact hA
  have hS₀ : (Nat.sqrt lo:ℝ)^2 ≤ (lo:ℝ) := by exact_mod_cast Nat.sqrt_le' lo
  have hS₁ : (hi:ℝ) < ((Nat.sqrt hi:ℝ)+1)^2 := by
    exact_mod_cast (by simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' hi : hi < (Nat.sqrt hi+1)^2)
  have hl : (Nat.sqrt lo:ℝ) ≤ √x*(S:ℝ) := by
    apply (sq_le_sq₀ (Nat.cast_nonneg _) hReal).mp
    rw [hSq]
    exact hS₀.trans hD₀
  have hh : √x*(S:ℝ) ≤ (Nat.sqrt hi:ℝ)+1 := by
    apply (sq_le_sq₀ hReal (by positivity)).mp
    rw [hSq]
    exact hD₁.trans hS₁.le
  simpa only [Box.Holds,Box.sqrt,Int.cast_natCast,Int.cast_add,Int.cast_one] using And.intro hl hh

end
end V8.RealModel.QuadCheck
