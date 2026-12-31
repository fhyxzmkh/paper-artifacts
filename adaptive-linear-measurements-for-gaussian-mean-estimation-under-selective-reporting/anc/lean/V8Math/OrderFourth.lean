import V8Math.OrderApprox
import V8Math.OrderCenter

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

theorem fourth_add (x y : ℝ) : (x+y)^4 ≤ 8*(x^4+y^4) := by
  have hh : (x+y)^2 ≤ 2*(x^2+y^2) := by linarith [sq_nonneg (x-y)]
  have he := pow_le_pow_left₀ (sq_nonneg _) hh 2
  linarith only [he,sq_nonneg (x^2-y^2)]

theorem surprise_distance (i : Fin (n+1)) (v : ℝ) :
    FourthLp (fun y => surprise i y-v) (uniformSample (n+1)) := by
  simpa only [sub_eq_add_neg] using (surprise_lp i).add (FourthLp.const (-v))

theorem fourth_center_bound (i : Fin (n+1)) :
    (∫ y, (surprise i y-center n i.val)^4 ∂uniformSample (n+1)) ≤ 296*step i.val^2 := by
  let r := moment n i.val 1
  have h1 := (surprise_distance i (center n i.val)).int_four
  have h2 := (surprise_distance i r).int_four
  have h3 : (r-center n i.val)^4 ≤ step i.val^2 := by
    have hb := pow_le_pow_left₀ (abs_nonneg _) (center_diff (Nat.le_of_lt_succ i.isLt)) 4
    rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ (moment n i.val 1-center n i.val)^4)] at hb
    exact hb.trans (pow_le_pow_of_le_one (step_pos _).le (step_max _) (by decide))
  have he (y : Reports (n+1)) : (surprise i y-center n i.val)^4 ≤
      8*((surprise i y-r)^4+(r-center n i.val)^4) := by
    simpa only [sub_add_sub_cancel] using fourth_add (surprise i y-r) (r-center n i.val)
  have h := integral_mono h1
    ((h2.add (integrable_const ((r-center n i.val)^4))).const_mul 8) he
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add h2 (integrable_const _),integral_const,
    probReal_univ,one_smul] at h
  unfold r at h h3
  rw [surprise_centered] at h
  linarith only [h,h3,fourth_upper i.isLt.le]

end Ranks

end
end V8.RealModel
