import RankSaving
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
open Filter Topology Module
open scoped Classical
noncomputable section
namespace Certificate


def boundary (k : ℝ) := k ^ ((3:ℝ) / 4)

theorem boundary_sq {k : ℝ} (hk : 0 < k) : boundary k ^ 2 = k * Real.sqrt k := by
  rw [boundary,← Real.rpow_mul_natCast hk.le,Real.sqrt_eq_rpow,
      show (3:ℝ) / 4 * (↑(2:ℕ):ℝ) = 1 + 1/2 by norm_num,Real.rpow_add hk,Real.rpow_one]

theorem below_gap {a b : ℝ} (hab : a^2 < b) :
    ∀ᶠ k : ℝ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ a * boundary k →
      s^2 * Real.sqrt k < b * ((k-s-1) * (k-s-2)) := by
  have h0 : Tendsto (fun k : ℝ => (a * boundary k + 2) / k) atTop (𝓝 0) := by
    have h : Tendsto (fun k : ℝ => boundary k / k) atTop (𝓝 0) := by
      have hr : Tendsto (fun k : ℝ => (Real.sqrt k)⁻¹) atTop (𝓝 0) :=
        Real.tendsto_sqrt_atTop.inv_tendsto_atTop
      have he := hr.sqrt
      rw [Real.sqrt_zero] at he
      apply he.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
      have hb : 0 < boundary k := Real.rpow_pos_of_pos hk _
      change Real.sqrt (Real.sqrt k)⁻¹ = _
      conv_rhs => rw [← Real.sqrt_sq (div_pos hb hk).le, div_pow,boundary_sq hk]
      congr 1
      field_simp
      nlinarith [Real.sq_sqrt hk.le]
    have ht := (tendsto_const_nhds (x := a) |>.mul h).add
      (tendsto_const_nhds (x := (2:ℝ)) |>.div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
    simpa only [mul_zero,zero_add,add_div,mul_div_assoc,id_eq] using ht
  have h1 : Tendsto (fun k : ℝ => (k - a * boundary k - 2) / k) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ))).sub h0
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    field_simp
    ring
  have h2 := (tendsto_const_nhds (x := b)).mul (h1.pow 2)
  rw [one_pow,mul_one] at h2
  filter_upwards [h2.eventually_const_lt hab,h1.eventually_const_lt zero_lt_one,
    eventually_gt_atTop (0:ℝ)] with k h hk' hk
  intro s hs hu
  have hb : 0 < b := lt_of_le_of_lt (sq_nonneg _) hab
  have hx : 0 < k - a * boundary k - 2 := (div_pos_iff_of_pos_right hk).mp hk'
  have he : a^2 * k^2 < b * (k - a * boundary k - 2)^2 := by
    rw [div_pow,← mul_div_assoc] at h
    exact (lt_div_iff₀ (by positivity)).mp h
  calc
    _ ≤ (a * boundary k)^2 * Real.sqrt k := by gcongr
    _ = a^2 * k^2 := by rw [mul_pow,boundary_sq hk]; nlinarith only [congrArg (fun x => a^2*k*x) (Real.sq_sqrt hk.le)]
    _ < _ := he
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) hx.le (by linarith)) hb.le


theorem above_gap {a b u : ℝ} (ha : 0 < a) (hu : 0 < u) (hb : 2*b < u*a^2) :
    ∀ᶠ k : ℝ in atTop, ∀ s : ℝ, s ≤ k → a * boundary k ≤ s →
      b * (k * Real.sqrt k) < u * (s*(s-1)/2) := by
  have hp := sub_pos.mpr hb
  filter_upwards [Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop (u / (u*a^2-2*b))),
    eventually_gt_atTop (0:ℝ)] with k h hk
  intro s hs hmin
  have h1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hp).mp h) hk
  have h2 : (a * boundary k)^2 ≤ s^2 :=
    pow_le_pow_left₀ (mul_pos ha (Real.rpow_pos_of_pos hk _)).le hmin _
  rw [mul_pow,boundary_sq hk] at h2
  nlinarith only [h1,mul_le_mul_of_nonneg_left h2 hu.le,mul_le_mul_of_nonneg_left hs hu.le]

theorem low_constants {a : ℝ} (ha : a^4 < 2/Real.pi) :
    ∃ b : ℝ, a^2 < b ∧ b < Real.sqrt (2/Real.pi) := by
  apply exists_between
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2/Real.pi),Real.sqrt_nonneg (2/Real.pi),sq_nonneg a]

theorem high_constants {a : ℝ} (ha : a^4 > 2*Real.pi) :
    ∃ b u : ℝ, Real.sqrt (Real.pi/2) < b ∧ 0 < u ∧ u < 1 ∧ 2*b < u*a^2 := by
  have h : Real.sqrt (Real.pi/2) < a^2 / 2 := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ Real.pi/2),Real.sqrt_nonneg (Real.pi/2),sq_nonneg a]
  obtain ⟨b,hb,hb'⟩ := exists_between h
  have hb0 := (Real.sqrt_pos_of_pos (by positivity : 0 < Real.pi/2)).trans hb
  have ha0 : 0 < a^2 := by linarith
  obtain ⟨u,h1,h2⟩ := exists_between (show 2*b/a^2 < 1 by rw [div_lt_iff₀ ha0]; linarith)
  exact ⟨b,u,hb,lt_trans (by positivity) h1,h2,(div_lt_iff₀ ha0).mp h1⟩

end Certificate