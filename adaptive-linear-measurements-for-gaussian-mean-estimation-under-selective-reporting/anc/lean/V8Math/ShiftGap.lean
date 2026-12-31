import V8Math.GaussianNorm

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def shiftGap (a x : ℝ) :=
  shiftLikelihood a x - shiftLikelihood 0 x - a*x - (a^2/2)*quadHermite x

theorem shiftGap_lp (a : ℝ) : MemLp (shiftGap a) 2 standardG :=
  (((shiftLikelihood_lp a).sub (shiftLikelihood_lp 0)).sub
    (standardG_memLp.const_mul a)).sub (quadHermite_lp.const_mul (a^2/2))

theorem shiftGap_coeff (a : ℝ) (n : ℕ) :
    normalCoeff (shiftGap_lp a) n = if 3 ≤ n then tiltSeriesTerm a n else 0 := by
  let hf := (shiftLikelihood_lp a).sub (shiftLikelihood_lp 0)
  let hg := standardG_memLp.const_mul a
  let hh := quadHermite_lp.const_mul (a^2/2)
  change normalCoeff ((hf.sub hg).sub hh) n = _
  rw [normalCoeff_sub (hf.sub hg) hh,normalCoeff_sub hf hg,
    normalCoeff_sub (shiftLikelihood_lp a) (shiftLikelihood_lp 0),normalCoeff_shift,normalCoeff_shift,
    normalCoeff_mul standardG_memLp a,normalCoeff_mul quadHermite_lp (a^2/2),
    normalCoeff_id,normalCoeff_quad]
  by_cases hn : 3 ≤ n
  · simp [hn,show n ≠ 1 by omega,show n ≠ 2 by omega,show n ≠ 0 by omega,tiltSeriesTerm]
  have hc : n=0 ∨ n=1 ∨ n=2 := by omega
  rcases hc with rfl|rfl|rfl
  · simp [tiltSeriesTerm]
  · simp [tiltSeriesTerm]
  · norm_num [tiltSeriesTerm,Nat.factorial]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem shiftGap_series (a : ℝ) :
    HasSum (fun n : ℕ => (a^2)^(n+3)/((n+3).factorial:ℝ)) (gNorm (shiftGap a)^2) := by
  have h := (hasSum_nat_add_iff' 3).mpr (normalCoeff_parseval (shiftGap_lp a))
  have he : (∑ i ∈ Finset.range 3, normalCoeff (shiftGap_lp a) i ^2) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [shiftGap_coeff,not_le.mpr (Finset.mem_range.mp hi)]
  rw [he,sub_zero] at h
  rw [gNorm_sq]
  apply h.congr_fun
  intro n
  rw [shiftGap_coeff,ite_eq_left (by omega : 3 ≤ n+3),sq (tiltSeriesTerm _ _),tiltSeries_mul,← sq]

theorem shiftGap_squared (a : ℝ) :
    gNorm (shiftGap a)^2 ≤ (a^2)^3/6 * Real.exp (a^2) := by
  refine hasSum_le ?_ (shiftGap_series a) ((exp_series_sum (a^2)).mul_left ((a^2)^3/6))
  intro n
  have ht := Nat.le_of_dvd (Nat.factorial_pos (n+3)) (Nat.factorial_mul_factorial_dvd_factorial_add n 3)
  have hc : (n.factorial:ℝ)*6 ≤ ((n+3).factorial:ℝ) := by
    rw [show Nat.factorial 3 = 6 by decide] at ht
    exact_mod_cast ht
  rw [pow_add,div_mul_div_comm,mul_comm _ ((a^2)^n),mul_comm (6:ℝ)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hc

theorem shiftGap_bound {a : ℝ} (ha : 0 ≤ a) :
    gNorm (shiftGap a) ≤ a^3*Real.exp (a^2/2)/√6 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6),sq (Real.exp _),← Real.exp_add,
    add_halves]
  exact (shiftGap_squared a).trans_eq (by ring)

end
end V8.RealModel
