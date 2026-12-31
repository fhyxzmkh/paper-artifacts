import V8Math.LogPrefactor

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {k δ : ℝ}

theorem capD_decay_two (hd : 0 ≤ δ) :
    (1+δ/2)*(0.6:ℝ)^δ ≤ 1 := by
  have he : Real.exp (1/2) ^ 2 = Real.exp 1 := by
    rw [sq,← Real.exp_add]
    norm_num
  have hx : Real.exp (1/2) ≤ 5/3 := by
    nlinarith [Real.exp_one_lt_d9]
  have hh : (0.6:ℝ) ≤ Real.exp (-(1/2)) := by
    rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith
  calc
    _ ≤ Real.exp (δ/2)*(Real.exp (-(1/2)))^δ :=
      mul_le_mul (by linarith [Real.add_one_le_exp (δ/2)])
        (Real.rpow_le_rpow (by norm_num) hh hd) (by positivity) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_mul,← Real.exp_add,show δ/2+ -(1/2)*δ = 0 by ring,Real.exp_zero]

theorem capD_prefactor_two (hd : 0 ≤ δ) :
    (2+δ)/((2:ℝ)^(1-δ)*((2:ℝ)+1)^δ)*((1:ℝ)^(1-δ)*0.9^δ) ≤ 1 := by
  have he : (0.6:ℝ) = 2*0.9/(2+1) := by norm_num
  have h := capD_decay_two hd
  rw [he,Real.div_rpow (by norm_num) (by norm_num),Real.mul_rpow (by norm_num) (by norm_num)] at h
  rw [Real.one_rpow,one_mul,Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one]
  exact le_trans (le_of_eq (by field_simp)) h

theorem capD_prefactor_three (hk : 3 ≤ k) (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    (k+δ)/(k^(1-δ)*(k+1)^δ)*((0.9:ℝ)^(1-δ)*0.9^δ) ≤ 1 := by
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<0.9),sub_add_cancel,Real.rpow_one]
  have h := capD_prefactor (by linarith : 0 < k) hd hu
  have hi : 1/(8*k^2) ≤ 1/72 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have ht := (h.trans (Real.exp_le_exp.mpr hi)).trans
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  linarith

end
end V8.RealModel
