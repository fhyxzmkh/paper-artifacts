import V8Math.BitSupport

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem hazard_lower (x : ℝ) : x ≤ H x := (le_div_iff₀ (Q_pos x)).mpr (mills x)

theorem hazard_upper {x : ℝ} (hx : 0 < x) : H x ≤ x+1/x := by
  rw [H,div_le_iff₀ (Q_pos x)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mills_lower x) (by positivity :
    0 ≤ x+1/x))
  exact le_of_eq (by field_simp)

theorem hazard_ratio {x d : ℝ} (hx : 0 < x) (hd : 0 ≤ d) :
    H (x+d)/H x ≤ 1+d/x+1/x^2 := by
  have hh := hazard_upper (add_pos_of_pos_of_nonneg hx hd)
  have ht : 1/(x+d) ≤ 1/x :=
    div_le_div_of_nonneg_left zero_le_one hx (le_add_of_nonneg_right hd)
  rw [div_le_iff₀ (H_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hazard_lower x) (by positivity :
    0 ≤ 1+d/x+1/x^2))
  rw [show (1+d/x+1/x^2)*x = x+d+1/x by field_simp]
  linarith

theorem scaled_Q_deriv (a b t : ℝ) :
    HasDerivAt (fun z => a*Q (z+b)) (-(H (t+b)*(a*Q (t+b)))) t := by
  have hh := ((dQ (t+b)).comp t ((hasDerivAt_id' t).add_const b)).const_mul a
  have hp := Q_pos (t+b)
  have he : -(H (t+b)*(a*Q (t+b))) = a*(-phi (t+b)*1) := by
    unfold H
    field_simp
  rw [he]
  exact hh

namespace PrivateBit

theorem left_pos (t : ℝ) : 0 < left t := mul_pos (by norm_num) (Q_pos _)
theorem right_pos (t : ℝ) : 0 < right t := mul_pos (by norm_num) (Q_pos _)

theorem dLeft (t : ℝ) : HasDerivAt left (-(H (t+1)*left t)) t := scaled_Q_deriv _ _ _
theorem dRight (t : ℝ) : HasDerivAt right (-(H (t+0.59)*right t)) t := scaled_Q_deriv _ _ _

theorem rising_odds : Monotone (fun t => right t / left t) := by
  apply monotone_of_hasDerivAt_nonneg (fun t => (dRight t).div (dLeft t) (left_pos t).ne')
  intro t
  change 0 ≤ (_:ℝ)/_
  apply div_nonneg _ (sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_right
    (H_mono (show t+0.59 ≤ t+1 by linarith)) (mul_pos (left_pos t) (right_pos t)).le
  linarith

theorem odds_two {t : ℝ} (ht : 3.78 ≤ t) : 2*left t < right t := by
  have h : 2*left 3.78 < right 3.78 := by
    rw [left,right,show (3.78:ℝ)+0.59 = 4.37 by norm_num,show (3.78:ℝ)+1 = 4.78 by norm_num]
    linarith [ratio_site]
  rw [← lt_div_iff₀ (left_pos t)]
  exact ((lt_div_iff₀ (left_pos _)).mpr h).trans_le (rising_odds ht)

theorem small_hazard_change {t : ℝ} (ht : 3.78 ≤ t) :
    H (t+1)/H (t+0.59) < √2 := by
  have hp : 4 ≤ t+0.59 := by linarith
  have ha := hazard_ratio (by linarith : 0 < t+0.59) (show (0:ℝ) ≤ 0.41 by norm_num)
  rw [show t+0.59+0.41 = t+1 by ring] at ha
  refine ha.trans_lt ?_
  have hb := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 0.41) (by norm_num) hp
  have hc := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
    (pow_le_pow_left₀ (by norm_num) hp 2)
  have hh : (1.3:ℝ) < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith

end PrivateBit

end
end V8.RealModel
