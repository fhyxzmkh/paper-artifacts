import V8Math.SignalBudget

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem sixth_band {ε : ℝ} (he : ε ∈ Icc (0:ℝ) 0.01) :
    (1+ε)^6-1 ≤ 6.16*ε ∧ 2 ≤ (1+ε)^6+(1-ε)^6 := by
  have hk (n : ℕ) : ε^(n+1) ≤ (0.01:ℝ)^n*ε := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.1 he.2 _) he.1
  constructor
  · linarith [hk 1,hk 2,hk 3,hk 4,hk 5,he.1]
  · linarith [sq_nonneg ε,show 0 ≤ ε^4 by positivity,show 0 ≤ ε^6 by positivity]

theorem coarse_exponents {ε t : ℝ} (he : ε ∈ Icc (0:ℝ) 0.01) (hp : 0 < ε)
    (ht : |t| ≤ 2.08*ε) :
    ((1+ε)^6-1)*Real.exp (3*t^2)+√(Real.exp (6*t^2)-1) < 11.5*ε ∧
    (1+ε)^6*Real.exp (3*t^2) < 1.07 := by
  have ht2 : t^2 ≤ (2.08*ε)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hd : 6*t^2 ≤ 0.002596 := by
    linarith [pow_le_pow_left₀ he.1 he.2 2]
  have ha := (tilt_factor_bound (by positivity : 0 ≤ 6*t^2) (by linarith)).1
  have hb : Real.exp (6*t^2) ≤ 1.003 := by
    linarith [mul_le_mul_of_nonneg_right hd (Real.exp_pos (6*t^2)).le]
  have hc : Real.exp (3*t^2) ≤ 1.002 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq,← Real.exp_add,show 3*t^2+3*t^2=6*t^2 by ring]
    linarith
  have hs : √(Real.exp (6*t^2)-1) ≤ 5.11*ε := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    calc
      _ ≤ Real.exp (6*t^2)*(6*t^2) := by linarith only [ha]
      _ ≤ 1.003*(6*(2.08*ε)^2) := mul_le_mul hb
        (mul_le_mul_of_nonneg_left ht2 (by norm_num)) (by positivity) (by norm_num)
      _ ≤ _ := by linarith only [sq_nonneg ε]
  have h := (sixth_band he).1
  constructor
  · linarith [mul_le_mul h hc (Real.exp_pos _).le (by positivity)]
  · linarith [mul_le_mul (by linarith [he.2] : (1+ε)^6 ≤ 1.0616) hc
      (Real.exp_pos _).le (by norm_num)]

end
end V8.RealModel
