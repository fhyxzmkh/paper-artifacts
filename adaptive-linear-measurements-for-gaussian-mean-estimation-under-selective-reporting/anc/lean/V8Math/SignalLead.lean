import V8Math.HermiteTwo

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {k t : ℝ}

theorem signalNorm_parseval (t : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    HasSum (fun n => x^n * normalCoeff (signalExcess_lp t) n ^ 2) (signalNorm t x ^ 2) := by
  have he : (√x)^2 + (√(1-x))^2 = 1 := by
    rw [Real.sq_sqrt hx.1,Real.sq_sqrt (sub_nonneg.mpr hx.2)]
    ring
  have hi := gaussianAverage_parseval he (signalExcess_lp t)
  rw [Real.sq_sqrt hx.1] at hi
  rw [signalNorm,Real.sq_sqrt (integral_nonneg (fun y => sq_nonneg _))]
  exact hi

theorem spectral_ratio (hk : 3 ≤ k) {n : ℕ} (hn : 3 ≤ n) :
    k^2 * (1/k)^n ≤ (8/3:ℝ)*(1/2)^n := by
  have hk0 : 0 < k := by linarith
  have hu : 1/k ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add,pow_add,← mul_assoc,← mul_assoc,
    show k^2*(1/k)^3 = 1/k by field_simp,show (8/3:ℝ)*(1/2)^3 = 1/3 by norm_num]
  exact mul_le_mul hu (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by norm_num)

theorem signal_lead_spectral (hk : 3 ≤ k) (ht : |t| ≤ 1) :
    (k*signalNorm t (1/k))^2 ≤
      (2/3)*(2*signalNorm t (1/2))^2 + (normalCoeff (signalExcess_lp t) 2)^2 := by
  have hk0 : 0 < k := by linarith
  have h0 := (normalCoeff_zero (signalExcess_lp t)).trans (signalExcess_mean ht)
  have h1 := (normalCoeff_one (signalExcess_lp t)).trans (signalExcess_first ht)
  have hs := (signalNorm_parseval t (show 1/k ∈ Icc (0:ℝ) 1 from
    ⟨by positivity,(div_le_one hk0).mpr (by linarith)⟩)).mul_left (k^2)
  have hu := ((signalNorm_parseval t (show (1:ℝ)/2 ∈ Icc 0 1 by constructor <;> norm_num)).mul_left
    (8/3)).add (hasSum_ite_eq (2:ℕ) (normalCoeff (signalExcess_lp t) 2 ^2))
  rw [mul_pow,show (2/3:ℝ)*(2*signalNorm t (1/2))^2 = (8/3)*signalNorm t (1/2)^2 by ring,
    ← hs.tsum_eq,← hu.tsum_eq]
  apply hs.summable.tsum_le_tsum _ hu.summable
  intro n
  by_cases hn : 3 ≤ n
  · rw [ite_eq_right (show n ≠ 2 by omega),add_zero,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (spectral_ratio hk hn) (sq_nonneg _)
  have hc : n=0 ∨ n=1 ∨ n=2 := by omega
  rcases hc with rfl|rfl|rfl
  · simp [h0]
  · simp [h1]
  · rw [ite_eq_left rfl,← mul_assoc,show k^2*(1/k)^2 = 1 by field_simp,one_mul]
    exact le_add_of_nonneg_left (by positivity)

theorem signalCoeff_two_bound (ht : |t| ≤ 1) :
    (normalCoeff (signalExcess_lp t) 2)^2 ≤ 4*(0.28:ℝ)^2*t^4 := by
  have hc := congrArg (fun z : ℝ => z^2) (signalCoeff_two ht)
  simp only [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),neg_sq] at hc
  have hb := pow_le_pow_left₀ (sq_nonneg capBiasUnit) biasUnit_bounds.2.1 2
  linarith only [hc,mul_le_mul_of_nonneg_left hb (sq_nonneg (t^2)),sq_nonneg (t^2)]

theorem signal_lead_high (ht : 0 < t) (he : t ≤ 0.01) (hk : 3 ≤ k)
    (hh : (2*signalNorm t (1/2))^2 ≤ (pairScoreVariance+1.1*t^2)*t^2) :
    k*signalNorm t (1/k) ≤ 0.202*t := by
  have hx : |t| ≤ 1 := by rw [abs_of_pos ht]; linarith
  have h := signal_lead_spectral hk hx
  have ht2 : t^2 ≤ 0.01^2 := by nlinarith
  have hv := mul_le_mul_of_nonneg_right pairScoreVariance_band.2.le (sq_nonneg t)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h,hh,signalCoeff_two_bound hx,hv,mul_le_mul_of_nonneg_right ht2
    (sq_nonneg t),sq_nonneg t]

theorem signal_lead_two (ht : 0 < t) (he : t ≤ 0.01)
    (hh : (2*signalNorm t (1/2))^2 ≤ (pairScoreVariance+1.1*t^2)*t^2) :
    2*signalNorm t (1/2) ≤ 0.246*t := by
  have ht2 : t^2 ≤ 0.01^2 := by nlinarith
  have hv := mul_le_mul_of_nonneg_right pairScoreVariance_band.2.le (sq_nonneg t)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hh,hv,mul_le_mul_of_nonneg_right ht2 (sq_nonneg t),sq_nonneg t]

end
end V8.RealModel
