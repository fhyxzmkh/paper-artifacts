import Paper.LatticeProductTaylor

set_option autoImplicit false

open Filter
open scoped Topology

namespace Paper

noncomputable def centeredIndependentSignPhi (n : ℕ) (m : Fin n → ℝ) (s : ℝ) : ℂ :=
  (∏ i, biasedSignCharacteristic (m i) (s/Real.sqrt n)) *
    Complex.exp (-(((s/Real.sqrt n)*(∑ i, m i) : ℝ) : ℂ)*Complex.I)

theorem tendsto_centeredIndependentSignPhi {n : ℕ → ℕ} (m : ∀ j, Fin (n j) → ℝ)
    (u : ℕ → ℝ) (hn : Tendsto n atTop atTop) (hu : Tendsto u atTop (𝓝 0))
    (hM : ∀ j i, |m j i| ≤ u j) (s : ℝ) :
    Tendsto (fun j => centeredIndependentSignPhi (n j) (m j) s) atTop
      (𝓝 ((Real.exp (-s^2/2) : ℝ) : ℂ)) := by
  have hnat : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hsqrt : Tendsto (fun j => Real.sqrt (n j : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp hnat
  have hSnorm : ∀ᶠ j in atTop, |s / Real.sqrt (n j : ℝ)| ≤ 1/2 := by
    filter_upwards [hsqrt.eventually (eventually_gt_atTop (max 1 (2*|s|)))] with j h
    have hP : 0 < Real.sqrt (n j : ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans h.le)
    rw [abs_div, abs_of_pos hP]
    exact (div_le_iff₀ hP).mpr (by linarith [(le_max_right (1 : ℝ) (2*|s|)).trans h.le])
  have hZ : Tendsto (fun j => |s|^4/(n j : ℝ) + |s|^3/Real.sqrt (n j : ℝ) + (u j)^2*s^2)
      atTop (𝓝 0) := by
    have h1 := (tendsto_inv_atTop_zero.comp hnat).const_mul (|s|^4)
    have h2 := (tendsto_inv_atTop_zero.comp hsqrt).const_mul (|s|^3)
    have h3 := (hu.pow 2).mul_const (s^2)
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0),
      add_zero] using (h1.add h2).add h3
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hZ
  filter_upwards [hn.eventually (eventually_gt_atTop 0), hSnorm,
    hu.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))] with j hj hs hjU
  rw [dist_eq_norm]
  exact biasedSign_product_centered_error hj (m j) ((abs_nonneg _).trans (hM j ⟨0,hj⟩))
    hjU.le (hM j) hs

end Paper
