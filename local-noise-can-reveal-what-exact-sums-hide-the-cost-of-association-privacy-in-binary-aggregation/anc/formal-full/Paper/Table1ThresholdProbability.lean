import Paper.IntegerThresholdTable
import Paper.Table1BlockLaw
import Paper.Table1PackedInput
import Mathlib.Analysis.Complex.Exponential

set_option autoImplicit false
set_option maxHeartbeats 0

namespace Paper

open scoped BigOperators

theorem table1_exp_one_interval :
    (55464002213405654539818183437977/20404066139399312202792960000000 : ℝ) ≤ Real.exp 1 ∧
      Real.exp 1 ≤ (7450664297334159593182242641834911/2740946218059307605908520960000000 : ℝ) := by
  let S : ℝ := ∑ j ∈ Finset.range 31, (1 : ℝ)^j/(j.factorial : ℝ)
  have hS : S = 55464002213405654539818183437977/20404066139399312202792960000000 := by
    norm_num [S, Finset.sum_range_succ, Nat.factorial_succ]
  have hlo : S ≤ Real.exp 1 := Real.sum_le_exp_of_nonneg (by norm_num) 31
  have h₀ : ‖((1 : ℝ) : ℂ)‖ / ((31 : ℕ).succ : ℝ) ≤ 1/2 := by norm_num
  have h := Complex.exp_bound' (n := 31) h₀
  have hCast : (S : ℂ) = ∑ j ∈ Finset.range 31, ((1 : ℝ) : ℂ)^j/(j.factorial : ℂ) := by simp [S]
  rw [← hCast, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real] at h
  rw [Real.norm_eq_abs] at h
  have hu := (abs_le.mp h).2
  rw [hS] at hlo hu
  refine ⟨hlo, ?_⟩
  norm_num [Nat.factorial_succ] at hu ⊢
  linarith only [hu]

theorem cubeSignSum_eq_layerIndex {T : ℕ} (u : Row T) :
    cubeSignSum u = (T : ℝ)-2*(layerIndex u).val := by
  have hSign (t : Fin T) : sign (u t) = 1-2*(if u t = false then (1 : ℝ) else 0) := by
    cases h : u t <;> norm_num [h, sign]
  rw [cubeSignSum]
  simp_rw [hSign]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  congr 1
  unfold layerIndex negativeCoordinates
  simp

noncomputable def table1ThresholdDensity (T : ℕ) (R : ℝ) (k : ℕ) (i : Fin (T+1)) : ℝ :=
  (2 : ℝ)^T * (if k ≤ T-i.val then R else 1) / integerThresholdLevelDenom T R k

theorem table1ThresholdDensity_eq {T : ℕ} {R : ℝ} (hR : 1 ≤ R) (k : ℕ) (u : Row T) :
    (integerThresholdMask T R hR k).density u = table1ThresholdDensity T R k (layerIndex u) := by
  have hd : (∑ y : Row T, integerThresholdRaw T R k (cubeSignSum y)) =
      integerThresholdLevelDenom T R k := by
    have h := cubeSignSum_sum_by_count (T := T) (integerThresholdRaw T R k)
    simpa only [integerThresholdRaw, integerThresholdLevelWeight, integerThresholdLevelDenom,
      sub_le_sub_iff_right, mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2), Nat.cast_le] using h
  have hc : ((T-layerIndex u : ℕ) : ℝ) = (T : ℝ)-(layerIndex u).val :=
    Nat.cast_sub (Nat.le_of_lt_succ (layerIndex u).isLt)
  have htest : 2*(k : ℝ)-(T : ℝ) ≤ (T : ℝ)-2*(layerIndex u).val ↔ k ≤ T-(layerIndex u).val := by
    rw [← Nat.cast_le (α := ℝ), hc]
    constructor <;> intro h <;> linarith
  unfold MaskLaw.density integerThresholdMask table1ThresholdDensity
  simp only [cube_card, Nat.cast_pow, Nat.cast_ofNat]
  rw [hd]
  simp only [integerThresholdRaw, cubeSignSum_eq_layerIndex, htest, mul_div_assoc]

end Paper

