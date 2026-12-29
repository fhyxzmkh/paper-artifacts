import Frequency
import RankFloor
open Real MeasureTheory Filter Topology
namespace Polar
noncomputable section

/-- From fixed-frequency comparisons to a dimension lower bound. The
hypotheses precede frequency integration and permit signed errors. -/
theorem endpoint_lower (F : ℕ → ℝ → ℝ) (L : ℝ → ℝ) (x K : ℝ)
    (iL : Integrable L posLine)
    (meas : ∀ n, AEStronglyMeasurable (F n) posLine)
    (dom : ∀ n, ∀ᵐ t ∂posLine, ‖F n t‖ ≤ K*logKernel x t)
    (point : ∀ t : ℝ, 0 < t → ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (L t)) ∧
      ∀ᶠ n in atTop, a n ≤ F n t) :
    (∫ t, L t ∂posLine) / π ≤
      liminf (fun n => (∫ t, F n t ∂posLine)/π) atTop := by
  have hl := frequency_lower F L x K iL meas dom (fun t ht b hb => by
    obtain ⟨a,h,e⟩ := point t ht
    filter_upwards [h.eventually (lt_mem_nhds hb),e] with n h1 h2
    exact lt_of_lt_of_le h1 h2)
  have hu : ∀ n, (∫ t, F n t ∂posLine) / π ≤
      (∫ t, K*logKernel x t ∂posLine) / π := by
    intro n
    have hi := (log_integral x).1.const_mul K
    apply div_le_div_of_nonneg_right _ pi_pos.le
    exact integral_mono_ae (hi.mono' (meas n) (dom n)) hi
      ((dom n).mono fun t ht => (le_abs_self _).trans ht)
  have lb := hl _ (sub_lt_self _ zero_lt_one)
  have hb : IsBoundedUnder (· ≥ ·) atTop (fun n => (∫ t, F n t ∂posLine)/π) := by
    refine ⟨((∫ t, L t ∂posLine)-1)/π,?_⟩
    show ∀ᶠ n in atTop, ((∫ t, L t ∂posLine)-1)/π ≤ (∫ t, F n t ∂posLine)/π
    exact lb.mono fun n h => div_le_div_of_nonneg_right h.le pi_pos.le
  apply (le_liminf_iff (isCoboundedUnder_ge_of_le _ hu) hb).mpr
  intro b hb'
  rw [lt_div_iff₀ pi_pos] at hb'
  exact (hl _ hb').mono fun n hn => (lt_div_iff₀ pi_pos).mpr hn

theorem rank_endpoint (F : ℕ → ℝ → ℝ) (δ : ℝ)
    (meas : ∀ n, AEStronglyMeasurable (F n) posLine)
    (dom : ∀ n, ∀ᵐ t ∂posLine, ‖F n t‖ ≤ 2*logKernel 1 t)
    (point : ∀ t : ℝ, 0 < t → ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (δ*floorK t)) ∧
      ∀ᶠ n in atTop, a n ≤ F n t) :
    δ/8 ≤ liminf (fun n => (∫ t, F n t ∂posLine)/π) atTop := by
  have h := endpoint_lower F _ 1 2 (floor_area.1.const_mul δ) meas dom point
  rw [integral_const_mul,floor_area.2] at h
  rwa [show δ/8 = δ*(π/8)/π by field_simp]

theorem lower_integrable (d : ℝ) : Integrable (lowerK d) posLine := by
  apply row_area.1.mono'
  · apply Measurable.aestronglyMeasurable
    unfold lowerK floorK rowK mpRoot
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hh : 0 < t := ht
    have hn : 0 ≤ floorK t := by unfold floorK; positivity
    rw [lowerK,Real.norm_of_nonneg (le_max_of_le_left hn)]
    exact max_le (floor_le_row hh) (div_le_self (row_positive t hh)
      (le_add_of_nonneg_right (by positivity)))

theorem row_endpoint (F : ℕ → ℝ → ℝ) (δ : ℝ)
    (meas : ∀ n, AEStronglyMeasurable (F n) posLine)
    (dom : ∀ n, ∀ᵐ t ∂posLine, ‖F n t‖ ≤ 2*logKernel 1 t)
    (point : ∀ t : ℝ, 0 < t → ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (δ*lowerK δ t)) ∧
      ∀ᶠ n in atTop, a n ≤ F n t) :
    δ * (∫ t, lowerK δ t ∂posLine) / π ≤
      liminf (fun n => (∫ t, F n t ∂posLine)/π) atTop := by
  have h := endpoint_lower F _ 1 2 ((lower_integrable δ).const_mul δ) meas dom point
  rwa [integral_const_mul] at h

end
end Polar

#print axioms Polar.endpoint_lower
#print axioms Polar.rank_endpoint
#print axioms Polar.lower_integrable
#print axioms Polar.row_endpoint
