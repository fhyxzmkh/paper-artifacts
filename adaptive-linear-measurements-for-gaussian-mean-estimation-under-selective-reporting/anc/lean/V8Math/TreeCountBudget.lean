import V8Math.TreeCountLog
import V8Math.QueryBudgetPad
import V8Math.QueryReportPrefix
import V8Math.SubsetCount

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 980000

namespace V8.RealModel
noncomputable section
namespace Search

theorem roundWeight_le_four_of_half (l : ℕ) {x t : ℝ} (hx : 1 ≤ x) (ht : 1 ≤ t)
    (hh : x/2 ≤ t) : roundWeight l x ≤ 4*roundWeight l t := by
  have hWt : 0 < roundWeight l t := zero_lt_one.trans_le (roundWeight_one l ht)
  rcases le_total x t with h|h
  · have hm := roundWeight_mono l hx h
    linarith only [hm,hWt]
  · have he := (roundWeight_ratio_bounds l ht h).2
    have hRat : x/t ≤ 2 := (div_le_iff₀ (zero_lt_one.trans_le ht)).mpr (by linarith only [hh])
    have hRat0 : 0 ≤ x/t := by positivity
    apply (div_le_iff₀ hWt).mp
    exact he.trans (by nlinarith only [pow_le_pow_left₀ hRat0 hRat 2])

theorem scaled_floor_window {N m l : ℕ} {ε x z α : ℝ}
    (hw : LinearWindow N m l ε x z) (hα : 0 < α) (hα1 : α ≤ 1/8)
    (hn : 2/α ≤ (m:ℝ)) :
    let e := effective N m l x
    let n := ⌊α*e⌋₊
    0 < n ∧ (α/2)*e ≤ (n:ℝ) ∧ (n:ℝ) ≤ α*e := by
  intro e n
  have hx : 1 ≤ x := by linarith [hw.big]
  have hm : (m:ℝ) ≤ e := effective_ge l hw.array hx
  have hTwo : 2 ≤ α*e := by
    have hh := (div_le_iff₀ hα).mp (hn.trans hm)
    simpa only [mul_comm] using hh
  have hN₂ : (n:ℝ) ≤ α*e := Nat.floor_le (by linarith only [hTwo])
  have hN₁ : (α/2)*e ≤ (n:ℝ) := by
    have hfloor : α*e < (n:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hfloor,hTwo,show α*e/2=(α/2)*e by ring]
  have hp : 0 < (n:ℝ) := by linarith only [hN₁,hTwo,show α*e/2=(α/2)*e by ring]
  exact ⟨by exact_mod_cast hp,hN₁,hN₂⟩

theorem scaled_tree_fits {N m l n nTotal B : ℕ} {ε x z t α D : ℝ}
    (hw : LinearWindow N m l ε x z) (ht : 128 ≤ t) (htx : x/2 ≤ t) (hD : 0 < D)
    (hα : 0 < α) (hα1 : α ≤ 1/8) (hDα : 112*D*α ≤ 1)
    (hn : (n:ℝ) ≤ α*effective N m l x)
    (hnTotal : (nTotal:ℝ) ≤ n+2*n/t^2) (hB : (B:ℝ) ≤ 28*D*n/roundWeight l t) :
    nTotal ≤ N ∧ B ≤ m := by
  have ht1 : 1 ≤ t := by linarith
  have hx1 : 1 ≤ x := by linarith [hw.big]
  have hw0 : 0 < roundWeight l t := zero_lt_one.trans_le (roundWeight_one l ht1)
  have hWeight := roundWeight_le_four_of_half l hx1 ht1 htx
  have hN : (n:ℝ) ≤ α*N := hn.trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hα.le)
  have hM : (n:ℝ) ≤ α*(m*roundWeight l x) := hn.trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hα.le)
  constructor
  · have hh : (nTotal:ℝ) ≤ N := by
      have ht2 : 2 ≤ t^2 := by nlinarith only [ht,sq_nonneg (t-128)]
      have hnE : 2*n/t^2 ≤ (n:ℝ) := (div_le_iff₀ (by positivity)).mpr
        (by nlinarith only [mul_le_mul_of_nonneg_right ht2 (Nat.cast_nonneg (α:=ℝ) n)])
      have hN1 := mul_le_mul_of_nonneg_right hα1 (Nat.cast_nonneg (α:=ℝ) N)
      linarith only [hnTotal,hnE,hN,hN1,Nat.cast_nonneg (α:=ℝ) N]
    exact_mod_cast hh
  · have hM' : (n:ℝ) ≤ α*(m*(4*roundWeight l t)) := hM.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWeight (by positivity)) hα.le)
    have hB' : (B:ℝ) ≤ 112*D*α*m := by
      calc
        _ ≤ _ := hB
        _ ≤ 28*D*(α*(m*(4*roundWeight l t)))/roundWeight l t :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM' (by positivity)) hw0.le
        _ = _ := by field_simp; ring
    exact_mod_cast hB'.trans ((mul_le_mul_of_nonneg_right hDα
      (Nat.cast_nonneg (α:=ℝ) m)).trans_eq (one_mul _))

end Search
end
end V8.RealModel
