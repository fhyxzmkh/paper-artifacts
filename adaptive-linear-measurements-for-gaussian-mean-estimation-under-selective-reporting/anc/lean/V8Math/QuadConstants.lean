import V8Math.QuadMachin
import V8Math.QuadTruncate

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace QuadCheck
set_option maxRecDepth 12000

def S : ℕ := 10^100
def b : ℕ := 7978845608028653558798921198687637369517172623298693153318516593413158517986036770025046678146138728
def rt : ℕ := 14142135623730950488016887242096980785696718753769480731766797379907324784621070388503875343276415727

theorem S_pos : 0 < S := by decide +kernel
theorem grid_pos : (0:ℝ) < S := by exact_mod_cast S_pos

theorem pi_bounds : (piGrid:ℝ)/10^105 < π ∧ π < (piGrid+1:ℝ)/10^105 := by
  have hp := (Rat.cast_lt (K := ℝ)).mpr machin_check.1
  have hq := (Rat.cast_lt (K := ℝ)).mpr machin_check.2
  push_cast [atanRat_cast] at hp hq
  exact ⟨hp.trans_le machin_bounds.1,machin_bounds.2.trans_lt hq⟩

theorem bias_bounds : (b:ℝ)/S < capBiasUnit ∧ capBiasUnit < (b+1:ℝ)/S := by
  have hl := pi_bounds.1
  have hu := pi_bounds.2
  have hs := grid_pos
  rw [capBiasUnit,Real.lt_sqrt (by positivity),Real.sqrt_lt (by positivity) (by positivity)]
  refine ⟨?_,?_⟩
  · rw [lt_div_iff₀ Real.pi_pos]
    apply (mul_le_mul_of_nonneg_left hu.le (sq_nonneg _)).trans_lt
    norm_num [S,b,piGrid]
  rw [div_lt_iff₀ Real.pi_pos]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hl.le (sq_nonneg _))
  norm_num [S,b,piGrid]

theorem root_bounds : (rt:ℝ)/S < √2 ∧ √2 < (rt+1:ℝ)/S := by
  have hs := grid_pos
  rw [Real.lt_sqrt (by positivity),Real.sqrt_lt (by positivity) (by positivity)]
  norm_num [rt,S]

theorem grid_power : (72:ℝ)^401/(Nat.factorial 401:ℝ) < 1/10^105 := by
  have h : (72:ℕ)^401*10^105 < Nat.factorial 401 := by decide +kernel
  rw [div_lt_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast h

theorem grid_exp : 2*exp 72 < 10^36 := by
  have he : exp 72 ≤ (3:ℝ)^72 := by
    convert pow_le_pow_left₀ (Real.exp_pos 1).le
      (by linarith only [Real.exp_one_lt_d9] : exp 1 ≤ 3) 72 using 1
    rw [← Real.exp_natCast_mul];norm_num
  linarith only [he]

end QuadCheck

end
end V8.RealModel
