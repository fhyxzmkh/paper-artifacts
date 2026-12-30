import Paper.Cube
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

noncomputable def normalizedSignSum (y : Row T) : ℝ :=
  (∑ t, sign (y t)) / Real.sqrt T

private theorem sum_exp_sign (a : ℝ) : ∑ b : Bool, Real.exp (a * sign b) = 2 * Real.cosh a := by
  rw [Fintype.sum_bool, Real.cosh_eq]
  simp only [sign, Bool.false_eq_true, ite_false, ite_true, mul_one, mul_neg]
  ring

theorem uniformMean_exp_normalizedSignSum (a : ℝ) :
    uniformMean (fun y : Row T => Real.exp (a * normalizedSignSum y)) =
      Real.cosh (a / Real.sqrt T) ^ T := by
  have h (y : Row T) : a * normalizedSignSum y = ∑ t, (a / Real.sqrt T) * sign (y t) := by
    rw [normalizedSignSum, ← Finset.mul_sum, div_mul_eq_mul_div, mul_div_assoc]
  simp only [uniformMean, h, Real.exp_sum]
  rw [← Fintype.prod_sum (fun _ : Fin T => fun b : Bool => Real.exp ((a / Real.sqrt T) * sign b))]
  simp only [sum_exp_sign, Finset.prod_const, Finset.card_univ, Fintype.card_fin, cube_card,
    Nat.cast_pow, Nat.cast_ofNat, mul_pow]
  field_simp

theorem uniformMean_exp_normalizedSignSum_le (hT : 0 < T) (a : ℝ) :
    uniformMean (fun y : Row T => Real.exp (a * normalizedSignSum y)) ≤ Real.exp (a ^ 2 / 2) := by
  rw [uniformMean_exp_normalizedSignSum]
  have hcs := Real.cosh_le_exp_half_sq (a / Real.sqrt T)
  have hcosh : 0 ≤ Real.cosh (a / Real.sqrt T) := by rw [Real.cosh_eq]; positivity
  refine (pow_le_pow_left₀ hcosh hcs T).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  have hsq : Real.sqrt (T : ℝ) ^ 2 = T := Real.sq_sqrt (Nat.cast_nonneg _)
  rw [div_pow, hsq]
  have ht : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp

private theorem exp_tail_from_uniformMean (g : Row T → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hG : uniformMean (fun y => Real.exp (a * g y)) ≤ Real.exp (a ^ 2 / 2)) :
    uniformMean (fun y => if a ≤ g y then 1 else 0) ≤ Real.exp (-(a ^ 2 / 2)) := by
  classical
  have hsum : (∑ y, Real.exp (a ^ 2) * (if a ≤ g y then (1 : ℝ) else 0)) ≤
      ∑ y, Real.exp (a * g y) := by
    apply Finset.sum_le_sum
    intro y _
    split
    · rename_i h
      rw [mul_one]
      exact Real.exp_le_exp.mpr (by simpa [pow_two] using mul_le_mul_of_nonneg_left h ha)
    · rw [mul_zero]
      exact Real.exp_nonneg _
  simp only [← Finset.mul_sum] at hsum
  have h := (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg (Fintype.card (Row T)))).trans hG
  rw [mul_div_assoc] at h
  calc
    _ ≤ Real.exp (a ^ 2 / 2) / Real.exp (a ^ 2) := by
      apply (le_div_iff₀ (Real.exp_pos _)).2
      simpa only [uniformMean, mul_comm (Real.exp (a ^ 2))] using h
    _ = _ := by rw [← Real.exp_sub]; congr 1; ring

theorem normalizedSignSum_upper_tail (hT : 0 < T) (a : ℝ) (ha : 0 ≤ a) :
    uniformMean (fun y : Row T => if a ≤ normalizedSignSum y then 1 else 0) ≤
      Real.exp (-(a ^ 2 / 2)) :=
  exp_tail_from_uniformMean normalizedSignSum a ha (uniformMean_exp_normalizedSignSum_le hT a)

theorem normalizedSignSum_lower_tail (hT : 0 < T) (a : ℝ) (ha : 0 ≤ a) :
    uniformMean (fun y : Row T => if normalizedSignSum y ≤ -a then 1 else 0) ≤
      Real.exp (-(a ^ 2 / 2)) := by
  have h := exp_tail_from_uniformMean (fun y : Row T => -normalizedSignSum y) a ha (by
    simpa only [neg_mul, mul_neg, neg_sq] using uniformMean_exp_normalizedSignSum_le hT (-a))
  simpa only [le_neg, neg_neg] using h

theorem normalizedSignSum_abs_tail (hT : 0 < T) (a : ℝ) (ha : 0 ≤ a) :
    uniformMean (fun y : Row T => if a ≤ |normalizedSignSum y| then 1 else 0) ≤
      2 * Real.exp (-(a ^ 2 / 2)) := by
  have hupper := normalizedSignSum_upper_tail (T := T) hT a ha
  have hlower := normalizedSignSum_lower_tail (T := T) hT a ha
  have hs : (∑ y : Row T, if a ≤ |normalizedSignSum y| then (1 : ℝ) else 0) ≤
      ∑ y : Row T, ((if a ≤ normalizedSignSum y then (1 : ℝ) else 0) +
        (if normalizedSignSum y ≤ -a then (1 : ℝ) else 0)) := by
    apply Finset.sum_le_sum
    intro y _
    rcases le_total 0 (normalizedSignSum y) with h | h
    · rw [abs_of_nonneg h]
      have ht : 0 ≤ (if normalizedSignSum y ≤ -a then (1 : ℝ) else 0) := by split <;> norm_num
      linarith
    · simp only [abs_of_nonpos h, le_neg]
      have ht : 0 ≤ (if a ≤ normalizedSignSum y then (1 : ℝ) else 0) := by split <;> norm_num
      linarith
  have h := div_le_div_of_nonneg_right hs (Nat.cast_nonneg (Fintype.card (Row T)))
  rw [Finset.sum_add_distrib, add_div] at h
  unfold uniformMean at *
  linarith

theorem uniform_normalizedSignSum_abs_moment (hT : 0 < T) (j : ℕ) :
    uniformMean (fun y : Row T => |normalizedSignSum y| ^ j) ≤
      (j.factorial : ℝ) * (2 * Real.exp (1 / 2)) := by
  have hpoint (y : Row T) : |normalizedSignSum y| ^ j ≤ (j.factorial : ℝ) *
      (Real.exp (normalizedSignSum y) + Real.exp (-normalizedSignSum y)) := by
    have hfact : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hexp : Real.exp |normalizedSignSum y| ≤
        Real.exp (normalizedSignSum y) + Real.exp (-normalizedSignSum y) := by
      rcases le_total 0 (normalizedSignSum y) with h | h
      · rw [abs_of_nonneg h]
        linarith [Real.exp_nonneg (-normalizedSignSum y)]
      · rw [abs_of_nonpos h]
        linarith [Real.exp_nonneg (normalizedSignSum y)]
    have hp := (div_le_iff₀ hfact).1
      (Real.pow_div_factorial_le_exp |normalizedSignSum y| (abs_nonneg _) j)
    exact hp.trans ((mul_le_mul_of_nonneg_right hexp hfact.le).trans_eq (mul_comm _ _))
  have hs := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ) fun y _ => hpoint y)
    (Nat.cast_nonneg (Fintype.card (Row T)))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, mul_div_assoc, add_div] at hs
  have hplus := uniformMean_exp_normalizedSignSum_le (T := T) hT 1
  have hminus := uniformMean_exp_normalizedSignSum_le (T := T) hT (-1)
  simp only [one_mul, one_pow] at hplus
  norm_num at hminus
  unfold uniformMean at *
  apply hs.trans
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg j.factorial)

end Paper