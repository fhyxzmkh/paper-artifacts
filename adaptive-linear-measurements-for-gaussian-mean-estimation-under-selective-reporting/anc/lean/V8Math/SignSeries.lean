import V8Math.SignKL

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def signVariance := 1-capBiasUnit^2
def signSeriesTerm (t : ℝ) (j : ℕ) := t^(2*j+2)/((2*(j:ℝ)+2)*(2*j+1))

variable {t : ℝ}

theorem twoPoint_series (ht : |t| < 1) : HasSum (signSeriesTerm t) (twoPointEntropy t) := by
  have h₂ : |t^2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs t,abs_nonneg t]
  have h := ((Real.hasSum_log_sub_log_of_abs_lt_one ht).mul_left (t/2)).sub
    ((Real.hasSum_pow_div_log_of_abs_lt_one h₂).mul_left (1/2))
  obtain ⟨hl,hu⟩ := abs_lt.mp ht
  rw [show 1-t^2 = (1+t)*(1-t) by ring,log_mul (by linarith : 1+t ≠ 0)
    (by linarith : 1-t ≠ 0)] at h
  convert h using 1
  · funext j
    simp only [signSeriesTerm,show 2*j+2 = 2*j+1+1 by omega,pow_succ]
    field_simp
    ring
  · unfold twoPointEntropy
    ring

theorem sign_entropy_series (ht : |t| < 1) :
    HasSum (fun j => signSeriesTerm t (j+1)) (signEntropy t-signVariance*t^2/2) := by
  have h := (hasSum_nat_add_iff' 1).mpr (twoPoint_series ht)
  rw [Finset.sum_range_one,signSeriesTerm] at h
  convert h using 1
  unfold signEntropy signVariance
  norm_num
  ring

theorem sign_entropy_error (ht : |t| ≤ 1/2) :
    0 ≤ signEntropy t-signVariance*t^2/2 ∧
    signEntropy t-signVariance*t^2/2 ≤ t^4/(12*(1-t^2)) := by
  have hp := sign_entropy_series (show |t| < 1 by linarith)
  have ht' : t^2 < 1 := by nlinarith [sq_abs t,abs_nonneg t]
  have hm := (hasSum_geometric_of_lt_one (sq_nonneg _) ht').mul_left (t^4/12)
  have h (i : ℕ) : signSeriesTerm t (i+1) ∈ Icc (0:ℝ) (t^4/12*(t^2)^i) := by
    rw [signSeriesTerm,show 2*(i+1)+2 = 4+2*i by omega,pow_add,pow_mul]
    push_cast
    have hu : 0 ≤ (t^2)^i := by positivity
    refine ⟨by positivity,?_⟩
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) i])
  have he := (hm.sub hp).nonneg (fun i => sub_nonneg.mpr (h i).2)
  refine ⟨hp.nonneg (fun i => (h i).1),(sub_nonneg.mp he).trans_eq ?_⟩
  rw [← div_eq_mul_inv,div_div]

end
end V8.RealModel
