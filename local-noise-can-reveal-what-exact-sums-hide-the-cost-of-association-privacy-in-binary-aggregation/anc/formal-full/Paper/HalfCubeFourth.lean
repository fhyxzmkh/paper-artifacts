import Paper.HalfCube
import Paper.CubeTail

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

noncomputable def normalizedBlockSignSum (V : Finset (Fin T)) (y : Row T) : ℝ :=
  blockSignSum V y / Real.sqrt (V.card : ℝ)

theorem uniformMean_exp_normalizedBlockSignSum (V : Finset (Fin T)) (a : ℝ) :
    uniformMean (fun y : Row T => Real.exp (a * normalizedBlockSignSum V y)) =
      Real.cosh (a / Real.sqrt (V.card : ℝ)) ^ V.card := by
  let b := a / Real.sqrt (V.card : ℝ)
  have he (y : Row T) : a * normalizedBlockSignSum V y = ∑ t ∈ V, b * sign (y t) := by
    unfold normalizedBlockSignSum blockSignSum b
    rw [← Finset.mul_sum, div_mul_eq_mul_div, mul_div_assoc]
  have hp (y : Row T) :
      Real.exp (a * normalizedBlockSignSum V y) =
        ∏ t, if t ∈ V then Real.exp (b * sign (y t)) else 1 := by
    rw [he, Real.exp_sum, ← Finset.prod_filter]
    simp
  have hrow (t : Fin T) :
      (∑ z : Bool, if t ∈ V then Real.exp (b * sign z) else 1) =
        2 * (if t ∈ V then Real.cosh b else 1) := by
    by_cases ht : t ∈ V
    · simp only [ht, ite_true, Fintype.sum_bool, Real.cosh_eq, sign, Bool.false_eq_true,
        ite_false, mul_one, mul_neg]
      ring
    · simp [ht]
  unfold uniformMean
  simp_rw [hp]
  rw [← Fintype.prod_sum (fun t (z : Bool) => if t ∈ V then Real.exp (b * sign z) else 1)]
  simp only [hrow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    cube_card, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.prod_filter]
  simp
  field_simp
  rfl

theorem uniformMean_exp_normalizedBlockSignSum_le (V : Finset (Fin T)) (a : ℝ)
    (hV : 0 < V.card) :
    uniformMean (fun y : Row T => Real.exp (a * normalizedBlockSignSum V y)) ≤
      Real.exp (a ^ 2 / 2) := by
  rw [uniformMean_exp_normalizedBlockSignSum]
  have hcs := Real.cosh_le_exp_half_sq (a / Real.sqrt (V.card : ℝ))
  have hn : 0 ≤ Real.cosh (a / Real.sqrt (V.card : ℝ)) := by rw [Real.cosh_eq]; positivity
  refine (pow_le_pow_left₀ hn hcs _).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg V.card)]
  have hV' : (V.card : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  field_simp

theorem uniformMean_normalizedBlock_abs_moment (V : Finset (Fin T)) (hV : 0 < V.card) (j : ℕ) :
    uniformMean (fun y : Row T => |normalizedBlockSignSum V y| ^ j) ≤
      (j.factorial : ℝ) * (2 * Real.exp (1 / 2)) := by
  have hpoint (y : Row T) : |normalizedBlockSignSum V y| ^ j ≤ (j.factorial : ℝ) *
      (Real.exp (normalizedBlockSignSum V y) + Real.exp (-normalizedBlockSignSum V y)) := by
    have hfact : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hexp : Real.exp |normalizedBlockSignSum V y| ≤
        Real.exp (normalizedBlockSignSum V y) + Real.exp (-normalizedBlockSignSum V y) := by
      rcases le_total 0 (normalizedBlockSignSum V y) with h | h
      · rw [abs_of_nonneg h]
        linarith [Real.exp_nonneg (-normalizedBlockSignSum V y)]
      · rw [abs_of_nonpos h]
        linarith [Real.exp_nonneg (normalizedBlockSignSum V y)]
    have hp := (div_le_iff₀ hfact).1
      (Real.pow_div_factorial_le_exp |normalizedBlockSignSum V y| (abs_nonneg _) j)
    exact hp.trans ((mul_le_mul_of_nonneg_right hexp hfact.le).trans_eq (mul_comm _ _))
  have hs := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ) fun y _ => hpoint y)
    (Nat.cast_nonneg (Fintype.card (Row T)))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, mul_div_assoc, add_div] at hs
  have hplus := uniformMean_exp_normalizedBlockSignSum_le V 1 hV
  have hminus := uniformMean_exp_normalizedBlockSignSum_le V (-1) hV
  simp only [one_mul, one_pow] at hplus
  norm_num at hminus
  unfold uniformMean at *
  apply hs.trans
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg j.factorial)

theorem halfCubeMask_normalizedBlock_fourth {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    (V : Finset (Fin T)) (hV : 0 < V.card) :
    ∑ y, (halfCubeMask hε hT).weight y * normalizedBlockSignSum V y ^ 4 ≤
      96 * Real.exp (1 / 2) := by
  have hn : 0 ≤ (Fintype.card (Row T) : ℝ) := Nat.cast_nonneg _
  have hupper (y : Row T) :
      (halfCubeMask hε hT).weight y ≤ 2 / (Fintype.card (Row T) : ℝ) :=
    (halfCubeMask_weight_bounds hε hT y).2.trans
      (div_le_div_of_nonneg_right (by linarith [halfCubeKappa_lt_one ε]) hn)
  calc
    _ ≤ ∑ y, (2 / (Fintype.card (Row T) : ℝ)) * normalizedBlockSignSum V y ^ 4 :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hupper y) (by positivity)
    _ = 2 * uniformMean (fun y => |normalizedBlockSignSum V y| ^ 4) := by
      unfold uniformMean
      rw [← Finset.mul_sum]
      have hh (y : Row T) : |normalizedBlockSignSum V y| ^ 4 = normalizedBlockSignSum V y ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
      simp only [hh, ← mul_div_assoc, mul_div_right_comm]
    _ ≤ _ := by
      have h := uniformMean_normalizedBlock_abs_moment V hV 4
      norm_num at h
      linarith only [h]

end Paper
