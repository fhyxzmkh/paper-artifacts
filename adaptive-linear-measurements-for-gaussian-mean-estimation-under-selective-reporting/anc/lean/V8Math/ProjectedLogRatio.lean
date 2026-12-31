import V8Math.ProjectedPath

open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace V8.RealModel.TailBridge
noncomputable section
variable {b : TailBridge} {l : ℝ} (hs : b.Safe l)
include hs

theorem Safe.projected_log_ratio_continuous : Continuous b.projectedLogRatio := by
  unfold projectedLogRatio
  have hn (x : ℝ) : b.pdf (-1) x ≠ 0 :=
    (hs.pdf_pos (by norm_num : |(-1:ℝ)| ≤ 1) x).ne'
  have hp (x : ℝ) : b.pdf 1 x ≠ 0 :=
    (hs.pdf_pos (by norm_num : |(1:ℝ)| ≤ 1) x).ne'
  exact (((b.pdf_cont 1).div (b.pdf_cont (-1)) hn).log (fun x => div_ne_zero (hp x) (hn x))).div_const 2

theorem Safe.projected_log_ratio_odd (x : ℝ) : b.projectedLogRatio (-x) = -b.projectedLogRatio x := by
  have hn := (hs.pdf_pos (by norm_num : |(-1:ℝ)| ≤ 1) x).ne'
  have hp := (hs.pdf_pos (by norm_num : |(1:ℝ)| ≤ 1) x).ne'
  rw [projectedLogRatio, projectedLogRatio, b.pdf_neg, b.pdf_neg, neg_neg, log_div hn hp, log_div hp hn]
  ring

private theorem Safe.projected_log_ratio_eq_excess {x : ℝ} (hx : b.t ≤ x) :
    b.projectedLogRatio x = b.excess x := by
  have ha : |(1:ℝ)| ≤ 1 := by norm_num
  rw [← hs.projected_score_tail ha (hx.trans (le_abs_self x)), hs.score_right ha hx]

/-- A single linear growth bound suffices for integration throughout the normalized path. -/
theorem Safe.projected_log_ratio_growth :
    ∃ C ≥ (0:ℝ), ∀ x, |b.projectedLogRatio x| ≤ C*(|x|+1) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -b.t) (b := b.t)).exists_bound_of_continuousOn
    hs.projected_log_ratio_continuous.continuousOn
  let C := max M b.h
  have hC : 0 ≤ C := b.hp.le.trans (le_max_right _ _)
  have hright (x : ℝ) (hx : b.t ≤ x) : |b.projectedLogRatio x| ≤ C*(|x|+1) := by
    rw [hs.projected_log_ratio_eq_excess hx, excess, abs_mul, abs_of_nonneg b.hp.le, abs_of_nonneg (sub_nonneg.mpr hx)]
    exact mul_le_mul (le_max_right _ _) (by linarith only [le_abs_self x, b.tp]) (sub_nonneg.mpr hx) hC
  refine ⟨C, hC, fun x => ?_⟩
  by_cases hx : |x| ≤ b.t
  · have h := hM x (abs_le.mp hx)
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_left M b.h).trans (le_mul_of_one_le_right hC (by linarith only [abs_nonneg x])))
  rcases le_total 0 x with h | h
  · exact hright x (by simpa only [abs_of_nonneg h] using (lt_of_not_ge hx).le)
  · have hu : b.t ≤ -x := by simpa only [abs_of_nonpos h] using (lt_of_not_ge hx).le
    have hr := hright (-x) hu
    rwa [hs.projected_log_ratio_odd, abs_neg, abs_neg] at hr

omit hs in
private theorem projected_pdf_order_center (b : TailBridge) {a x : ℝ}
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hxt : |x| ≤ b.t) : b.pdf a x ≤ b.pdf (-a) x := by
  have hk : 0 ≤ b.k a := by
    unfold k
    exact div_nonneg (mul_nonneg (mul_nonneg ha b.hp.le) (b.evenD_ge _ _)) (b.B_pos _).le
  unfold pdf rel
  rw [b.weight_inside a hxt, b.weight_inside (-a) hxt, b.d_neg, b.k_neg]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ b.cp.le) (phi_pos x).le
  refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ (b.tent_ge x)) 1
  nlinarith only [mul_nonneg hk hx]

omit hs in
private theorem projected_pdf_order_tail (b : TailBridge) {a x : ℝ}
    (ha : 0 ≤ a) (hx : b.t ≤ x) : b.pdf (-a) x ≤ b.pdf a x := by
  unfold pdf rel
  rw [b.weight_right (-a) hx,b.weight_right a hx]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) b.cp.le)
    (phi_pos x).le
  apply mul_le_mul_of_nonneg_right (by linarith only [ha])
  exact mul_nonneg b.hp.le (sub_nonneg.mpr hx)

/-- The endpoint log likelihood ratio and the current imbalance have the same sign. -/
theorem Safe.projected_log_ratio_aligned {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    0 ≤ b.projectedLogRatio x * (b.pdf a x-b.pdf (-a) x) := by
  have hsign (z : ℝ) (hz : 0 ≤ z) :
      0 ≤ b.projectedLogRatio z * (b.pdf a z-b.pdf (-a) z) := by
    by_cases hc : |z| ≤ b.t
    · have h := projected_pdf_order_center b zero_le_one hz hc
      have he := hs.pdf_pos (by norm_num : |(-1:ℝ)| ≤ 1) z
      have he' := hs.pdf_pos (by norm_num : |(1:ℝ)| ≤ 1) z
      have hlog : b.projectedLogRatio z ≤ 0 := by
        unfold projectedLogRatio
        apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
        exact log_nonpos (div_pos he' he).le ((div_le_one he).mpr h)
      exact mul_nonneg_of_nonpos_of_nonpos hlog
        (sub_nonpos.mpr (projected_pdf_order_center b ha hz hc))
    · have ht : b.t ≤ z := by simpa only [abs_of_nonneg hz] using (lt_of_not_ge hc).le
      rw [hs.projected_log_ratio_eq_excess ht]
      exact mul_nonneg (mul_nonneg b.hp.le (sub_nonneg.mpr ht))
        (sub_nonneg.mpr (projected_pdf_order_tail b ha ht))
  rcases le_total 0 x with h | h
  · exact hsign x h
  · have hr := hsign (-x) (neg_nonneg.mpr h)
    rw [hs.projected_log_ratio_odd,b.pdf_neg,b.pdf_neg,neg_neg,neg_mul,← mul_neg,neg_sub] at hr
    exact hr

end
end V8.RealModel.TailBridge
