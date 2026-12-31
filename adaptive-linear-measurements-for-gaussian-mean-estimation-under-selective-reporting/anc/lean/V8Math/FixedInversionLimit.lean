import V8Math.FixedInversion

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

theorem site_ratio_bound {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    |t/u-1| ≤ |t^2-u^2|/u^2 := by
  rw [div_sub_one hu.ne',abs_div,abs_of_pos hu,sq_sub_sq,abs_mul,abs_of_pos (add_pos ht hu)]
  rw [le_div_iff₀ (sq_pos_of_pos hu),show |t-u|/u*u^2 = |t-u| *u by field_simp]
  rw [mul_comm (t+u)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ht.le) (abs_nonneg _)

variable {ι : Type*} {F : Filter ι} {ε t u : ι → ℝ} {m : ι → ℕ} {b : ℝ}

theorem star_ratio_limit (hs : ∀ᶠ i in F, FixedSite (m i) (ε i) (t i))
    (he : ∀ᶠ i in F, ε i ∈ Ioc (0:ℝ) (1/2)) (hu : Tendsto u F atTop)
    (hb : 0 < b) (hm : Tendsto (fun i => m i/starBudget (ε i) (u i)) F (𝓝 b)) :
    Tendsto (fun i => t i/u i) F (𝓝 1) := by
  have hr := (((hm.log hb.ne').const_mul 2).sub_const 2).abs
  have hd : Tendsto (fun i => (u i)^2) F atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hr.div_atTop hd)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hs,he,hu.eventually (eventually_gt_atTop 0)] with i hi hε hp
  rw [Real.norm_eq_abs]
  exact (site_ratio_bound hi.1 hp).trans (div_le_div_of_nonneg_right
    (hi.star_bound hε hp) (sq_nonneg _))

theorem star_offset_limit (hs : ∀ᶠ i in F, FixedSite (m i) (ε i) (t i))
    (he : ∀ᶠ i in F, ε i ∈ Ioc (0:ℝ) (1/2)) (hu : Tendsto u F atTop)
    (hb : 0 < b) (hm : Tendsto (fun i => m i/starBudget (ε i) (u i)) F (𝓝 b)) :
    Tendsto (fun i => t i^2-u i^2) F (𝓝 (2*log b-2)) := by
  have hr : Tendsto (fun i => u i/t i) F (𝓝 1) := by
    simpa only [inv_div,inv_one] using (star_ratio_limit hs he hu hb hm).inv₀ one_ne_zero
  have h := (((hm.log hb.ne').const_mul 2).sub_const 2).add ((hr.log one_ne_zero).const_mul 6)
  simp only [log_one,mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [hs,he,hu.eventually (eventually_gt_atTop 0)] with i hi hε hp
  exact (hi.star_log hε hp).symm

end
end V8.RealModel
