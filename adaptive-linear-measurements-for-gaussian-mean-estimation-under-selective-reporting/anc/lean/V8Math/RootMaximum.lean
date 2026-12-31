import V8Math.BitRootTail

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem sqrt_score_deriv {f : ℝ → ℝ} {x a : ℝ} (h : HasDerivAt f (-(a*f x)) x)
    (hp : 0 < f x) : HasDerivAt (fun y => √(f y)) (-(a*√(f x))/2) x := by
  have hs := Real.sqrt_pos_of_pos hp
  have e : -(a*√(f x))/2 = -(a*f x)/(2*√(f x)) := by
    field_simp
    rw [Real.sq_sqrt hp.le]
  rw [e]
  exact h.sqrt hp.ne'

namespace PrivateBit

def diff (t : ℝ) := √(right t)-√(left t)

theorem dDiff (t : ℝ) : HasDerivAt diff
    (-(H (t+0.59)*√(right t))/2 - (-(H (t+1)*√(left t))/2)) t :=
  (sqrt_score_deriv (dRight _) (right_pos _)).sub (sqrt_score_deriv (dLeft _) (left_pos _))

theorem diff_anti : StrictAntiOn diff (Ici 3.78) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (fun t _ => (dDiff t).continuousAt.continuousWithinAt)
    (fun t _ => (dDiff t).hasDerivWithinAt)
  intro t ht
  have hh : 3.78 ≤ t := interior_subset ht
  have he := (div_lt_iff₀ (H_pos _)).mp (small_hazard_change hh)
  have hs := Real.sqrt_lt_sqrt (mul_pos (by norm_num) (left_pos _)).le (odds_two hh)
  rw [Real.sqrt_mul (by norm_num)] at hs
  have h₁ := mul_lt_mul_of_pos_right he (Real.sqrt_pos_of_pos (left_pos t))
  have h₂ := mul_lt_mul_of_pos_left hs (H_pos (t+0.59))
  linarith

theorem diff_site : diff 3.78 < 0.0006159 := by
  have h := root_site
  have h₀ : √(1000000:ℝ) = 1000 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  rw [Real.sqrt_mul (by norm_num),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1000000),h₀,
    show Q 4.37/2 = 0.5*Q 4.37 by ring] at h
  rw [diff,right,left,show (3.78:ℝ)+0.59 = 4.37 by norm_num,show (3.78:ℝ)+1 = 4.78 by norm_num]
  linarith

theorem diff_sq {t : ℝ} (ht : 3.78 ≤ t) : (√(right t)-√(left t))^2 ≤ 0.0006159^2 := by
  have he := diff_anti.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hp := sub_nonneg.mpr (Real.sqrt_le_sqrt (show left t ≤ right t by
    linarith [odds_two ht,left_pos t]))
  exact pow_le_pow_left₀ hp (he.trans diff_site.le) _

theorem support_root {l : ℝ} (hl : 0 < l) (t : ℝ) :
    (l-1)*support l t ≤ (√(right t)-√(left t))^2 := by
  have h := sq_nonneg (√(right t)-l*√(left t))
  rw [sub_sq,mul_pow,Real.sq_sqrt (right_pos t).le,Real.sq_sqrt (left_pos t).le] at h
  rw [support,sub_sq,Real.sq_sqrt (right_pos t).le,Real.sq_sqrt (left_pos t).le]
  field_simp
  linarith

theorem support_root_eq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (√q/√p-1)*(q/(√q/√p)-p) = (√q-√p)^2 := by
  have h := Real.sqrt_pos_of_pos hp
  have h' := Real.sqrt_pos_of_pos hq
  rw [show q/(√q/√p) = √q*√p by field_simp;rw [Real.sq_sqrt hq.le]]
  field_simp
  linear_combination (√q-√p) * Real.sq_sqrt hp.le

end PrivateBit

end
end V8.RealModel
