import V8Math.WeakWidths

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem weak_prior_fraction {n w r : ℝ} (hn : 0 < n) (hr : 0 < r) (hw : w^2 = (1/n)/r) :
    (1-π^2*r)*(1/n) ≤ w^2/(w^2*n+π^2) := by
  have hh : 0 < 1+π^2*r := by positivity
  have he : w^2/(w^2*n+π^2) = (1/n)/(1+π^2*r) := by
    rw [hw]
    field_simp
  rw [he,le_div_iff₀ hh,mul_right_comm]
  apply mul_le_of_le_one_left (by positivity)
  nlinarith [sq_nonneg (π^2*r)]

theorem weak_transfer_fraction {a w u s r : ℝ}
    (hr : 0 < r) (hu : r ≤ 1) (hw : w^2 = a/r) (h : s ≤ r^2) :
    4*(w+u)^2*(2^14*s) ≤ 2^17*r*(a+u^2) := by
  have hh : w^2*r = a := (eq_div_iff hr.ne').mp hw
  have hk : (w+u)^2*r ≤ 2*(a+u^2) := by
    have h₂ := mul_le_mul_of_nonneg_right
      (show (w+u)^2 ≤ 2*(w^2+u^2) by linarith [sq_nonneg (w-u)]) hr.le
    linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg u)]
  have hl := mul_le_mul_of_nonneg_left h (sq_nonneg (w+u))
  linarith [mul_le_mul_of_nonneg_right hk hr.le]

theorem weak_fraction {n w u s r : ℝ} (hn : 0 < n) (hs : 0 ≤ s) (hr : 0 < r)
    (hu : r ≤ 1) (hw : w^2 = (1/n)/r) (h : s ≤ r^2) :
    (1-(π^2+1+2^17)*r)*(1/n+u^2) ≤
      w^2/(w^2*n+π^2)+(1-s^2)*u^2-4*(w+u)^2*(2^14*s) := by
  have hx : s ≤ r := h.trans (by nlinarith)
  have hy : s^2 ≤ r := by nlinarith
  have hd := weak_transfer_fraction (u := u) hr hu hw h
  linarith only [hd,weak_prior_fraction hn hr hw,mul_le_mul_of_nonneg_right hy (sq_nonneg u),
    show 0 ≤ r*(1/n) by positivity,show 0 ≤ π^2*r*u^2 by positivity]

theorem weakSmall_lower {N m : ℕ} {ε : ℝ} (hd : BudgetDomain N m ε)
    (hn : 16 ≤ N) (hs : weakSmooth m ε ≤ 1/2) (hu : weakSlack N m ε ≤ 1) :
    (1-(π^2+1+2^17)*weakSlack N m ε)*weakSmall N ε ≤ adaptiveMinimax N m ε := by
  have h := adaptive_prior_bound hd (weakWidth_mem hd hn)
    (show weakSmooth m ε ∈ Ioc (0:ℝ) (1/2) from ⟨weakSmooth_pos hd,hs⟩)
  rw [weakSmooth_error hd] at h
  have hp : (0:ℝ) < N := by exact_mod_cast hd.1.trans hd.2.1
  exact (weak_fraction hp (weakSmooth_pos hd).le (weakSlack_pos hd) hu
    (weakWidth_formula hd) (weakSlack_smooth _ _ _)).trans h

end
end V8.RealModel
