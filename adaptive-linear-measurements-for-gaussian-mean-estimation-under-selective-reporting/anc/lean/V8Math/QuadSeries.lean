import V8Math.QuadRounding

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace QuadCheck

theorem mon_sum (z : ℝ) : HasSum (mon z) (exp z) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp z

theorem mon_decreasing {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : u ≤ n+1) :
    Antitone (fun i : ℕ => mon u (i+n)) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [show i+1+n = i+n+1 by omega,mon_succ]
  exact mul_le_of_le_one_right (by unfold mon;positivity)
    ((div_le_one (by positivity)).mpr (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]))

theorem mon_remainder {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : u ≤ n+1) :
    |exp (-u)-expCut n (-u)| ≤ mon u n := by
  have he : HasSum (fun i => mon (-u) (i+n)) (exp (-u)-expCut n (-u)) :=
    (hasSum_nat_add_iff (f := mon (-u)) n).mpr (by
      change HasSum _ (exp (-u)-expCut n (-u)+expCut n (-u))
      rw [sub_add_cancel];exact mon_sum _)
  have hh : HasSum (fun i => (-1)^i*mon u (i+n))
      ((-1)^n*(exp (-u)-expCut n (-u))) := by
    have h (i : ℕ) : (-1:ℝ)^n*mon (-u) (i+n) = (-1)^i*mon u (i+n) := by
      have hw : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul];norm_num
      rw [mon,mon,neg_pow u,pow_add (-1:ℝ)]
      linear_combination ((-1:ℝ)^i*u^(i+n)/(↑(i+n).factorial:ℝ)) * hw
    simpa only [h] using he.mul_left ((-1:ℝ)^n)
  have ha := mon_decreasing hu hn
  have h1 := ha.alternating_series_le_tendsto hh.tendsto_sum_nat 0
  have h2 := ha.tendsto_le_alternating_series hh.tendsto_sum_nat 0
  simp only [mul_zero,Finset.range_zero,Finset.sum_empty,zero_add,Finset.sum_range_one,
    pow_zero,one_mul] at h1 h2
  rw [← abs_of_nonneg h1] at h2
  simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using h2

theorem series_zero (z : ℝ) (n : ℕ) : series 0 z n = expCut n z := by
  simp [series_def,term,mon,expCut]

theorem series_two (x : ℝ) (n : ℕ) : x*series 2 (-x^2/2) n = tailCut n x := by
  rw [series_def,Finset.mul_sum,tailCut]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mon,term,Nat.cast_ofNat]
  ring

end QuadCheck

end
end V8.RealModel
