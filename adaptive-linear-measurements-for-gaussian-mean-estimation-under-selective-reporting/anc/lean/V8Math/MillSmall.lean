import V8Math.RampAlt
import V8Math.MillionNumbers
import V8Math.CenterTailCost

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def millUnit : ℝ := capBiasUnit*0.012
def millWidth (k : ℕ) : ℝ := 0.001+0.0002*k

theorem mill_width_pos {k : ℕ} (hk : k ≤ 100) :
    millWidth k ∈ Ioc (0:ℝ) 0.021 := by
  have hb : (k:ℝ) ≤ 100 := by exact_mod_cast hk
  unfold millWidth
  exact ⟨by positivity,by linarith⟩

theorem millUnit_bounds : millUnit ∈ Icc (0.00957:ℝ) 0.00958 := by
  unfold millUnit
  have hb := biasUnit_bounds
  exact ⟨by linarith [hb.2.2.1],by nlinarith [hb.2.1]⟩

theorem millUnit_pos : 0 < millUnit := by linarith [millUnit_bounds.1]

theorem millUnit_sq :
    millUnit^2 ∈ Icc (0.0000916732472209:ℝ) 0.000091673247221 := by
  unfold millUnit
  rw [mul_pow]
  exact ⟨by linarith [capBias_tight.1],by linarith [capBias_tight.2]⟩

theorem mill_small_eps : (0.012:ℝ) ∈ Ioc (0:ℝ) (1/2) := by norm_num

variable {d : ℝ}

theorem mill_small_y (hd : d ∈ Ioc (0:ℝ) 0.021) :
    millY 0.012 d ∈ Icc (0:ℝ) 0.000053 := by
  have hd' := hd.1
  have hb := biasUnit_pos
  have hq : millQ d ≤ 1 := sub_le_self _ (mul_nonneg (by positivity)
    (by nlinarith [hd.2]))
  have hj : 0.9999^2 ≤ millJ d^2 := pow_le_pow_left₀ (by norm_num) (millJ_range hd).1 2
  have ht := mul_le_mul millUnit_sq.1 hj (by norm_num) (sq_nonneg _)
  refine ⟨(mill_entropy mill_small_eps hd).2,?_⟩
  unfold millY
  unfold millUnit at ht
  linarith only [hq,ht]

theorem mill_tail_tiny {a : ℝ} (ha : |a| ≤ 0.01) :
    centerTailCost a 0.1 < millUnit^2*(1/10^15) := by
  have ht := centerTailCost_exp ha (by norm_num : (0:ℝ) < 0.1) le_rfl
  rw [show (0.49:ℝ)/0.1^2 = 49 by norm_num, Real.exp_neg] at ht
  have h : (2.7:ℝ)^49 ≤ Real.exp 49 := by
    calc
      _ ≤ (Real.exp 1)^49 := pow_le_pow_left₀ (by norm_num)
        (by linarith only [Real.exp_one_gt_d9]) 49
      _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  rw [← one_div] at ht
  apply (ht.trans (one_div_le_one_div_of_le (by norm_num) h)).trans_lt
  linarith only [millUnit_sq.1]

end
end V8.RealModel
