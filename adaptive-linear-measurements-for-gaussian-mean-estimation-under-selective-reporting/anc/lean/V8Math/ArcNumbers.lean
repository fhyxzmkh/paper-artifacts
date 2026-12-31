import V8Math.CapInfo
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem third_arc_lower : 0.33983690 ≤ Real.arcsin (1/3) := by
  have hs : Real.sin 0.33983690 ≤ 1/3 := by
    apply le_trans (Real.sin_lt_sum_of_pos (by norm_num : (0:ℝ) < 0.33983690)
      (show Odd 5 from ⟨2,rfl⟩)).le
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h := Real.arcsin_le_arcsin hs
  rwa [Real.arcsin_sin (by linarith [Real.pi_gt_d20]) (by linarith [Real.pi_gt_d20])] at h

theorem quarter_arc_upper : Real.arcsin (1/4) ≤ 0.252745 := by
  have hs : 1/4 ≤ Real.sin 0.252745 := by
    apply le_trans _ (Real.sum_lt_sin_of_pos (by norm_num : (0:ℝ) < 0.252745)
      (show Even 2 from ⟨1,rfl⟩) (by norm_num)).le
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h := Real.arcsin_le_arcsin hs
  rwa [Real.arcsin_sin (by linarith [Real.pi_gt_d20]) (by linarith [Real.pi_gt_d20])] at h

def capVFour := ∫ x, capScore 4 x ^ 2 ∂standardG

theorem capVFour_bound : capVFour ≤ 0.02801 := by
  rw [capVFour,capScore_second (by norm_num),div_mul_eq_mul_div,div_le_iff₀ pi_pos]
  norm_num
  linarith only [quarter_arc_upper,Real.pi_gt_d20]

def capFourthExact :=
  -7*(2*halfUnit)^4 + 6*(2*halfUnit)^2*(4/3+8/(π*√3)) -
    48*(2*halfUnit)^2*(2/π)*Real.arcsin (1/3) + 16/5

theorem capFourthExact_bound : capFourthExact < 0.04738 := by
  have hs : 0 < √(3:ℝ) := by positivity
  have he : √(3:ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : √(3:ℝ) ≤ 1.732050808 := by nlinarith
  have hp : π^2 ≤ (3.141592654:ℝ)^2 :=
    pow_le_pow_left₀ pi_pos.le (by linarith [Real.pi_lt_d20]) _
  have hv : capFourthExact =
      (-112+32*π+64*√3-384*Real.arcsin (1/3))/π^2+16/5 := by
    rw [capFourthExact,show (2*halfUnit)^4 = ((2*halfUnit)^2)^2 by ring,
      mul_pow (2:ℝ) halfUnit,halfUnit_sq]
    field_simp
    ring_nf
    rw [he]
    ring
  rw [hv,← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)]
  linarith only [hp,h3,Real.pi_lt_d20,third_arc_lower]

end
end V8.RealModel
