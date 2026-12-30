import Paper.MomentSupportVector

set_option autoImplicit false

namespace Paper

open MeasureTheory Set
open scoped RealInnerProductSpace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

theorem supportProfile_maximizer_ae (f w : Lp ℝ 2 μ) {R b : ℝ}
    (hw : w ∈ l2WeightBox μ R) (hb : supportProfile μ R f b = 0)
    (he : ⟪f,w⟫ = b*⟪constL2 μ 1,w⟫) :
    ∀ᵐ x ∂μ, (b < f x → w x = R) ∧ (f x < b → w x = 1) := by
  let d (x : α) := f x-b+(R-1)*max (f x-b) 0-(f x-b)*w x
  have hdi : Integrable d μ := (supportProfile_integrable f R b).sub (l2_weighted_shift_integrable f w b)
  have hd : ∀ᵐ x ∂μ, 0 ≤ d x := by
    filter_upwards [hw] with x hx
    by_cases h : b ≤ f x
    · unfold d
      rw [max_eq_left (sub_nonneg.mpr h)]
      nlinarith [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr h)]
    · unfold d
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),mul_zero,add_zero]
      nlinarith [mul_le_mul_of_nonpos_left hx.1 (sub_nonpos.mpr (le_of_not_ge h))]
  have h0 : (∫ x, d x ∂μ) = 0 := by
    unfold d
    rw [integral_sub (supportProfile_integrable f R b) (l2_weighted_shift_integrable f w b)]
    change supportProfile μ R f b-(∫ x, (f x-b)*w x ∂μ) = 0
    rw [hb,l2_weighted_shift_integral,he,sub_self,sub_zero]
  have hEq := (integral_eq_zero_iff_of_nonneg_ae hd hdi).mp h0
  filter_upwards [hw,hEq] with x hx hz
  have hdz : d x = 0 := hz
  constructor
  · intro h
    apply le_antisymm hx.2
    by_contra! h'
    unfold d at hdz
    rw [max_eq_left (sub_nonneg.mpr h.le)] at hdz
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr h')]
  · intro h
    apply le_antisymm _ hx.1
    by_contra! h'
    unfold d at hdz
    rw [max_eq_right (sub_nonpos.mpr h.le),mul_zero,add_zero] at hdz
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr h')]

theorem strict_weight_lt_profile_root (f w : Lp ℝ 2 μ) {R b : ℝ}
    (hw : ∀ᵐ x ∂μ, 1 < w x ∧ w x < R)
    (hnot : ¬ (fun x => f x) =ᵐ[μ] (fun _ => b))
    (hb : supportProfile μ R f b = 0) :
    ⟪f,w⟫ / ⟪constL2 μ 1,w⟫ < b := by
  have hw' : w ∈ l2WeightBox μ R := hw.mono fun _ hx => ⟨hx.1.le,hx.2.le⟩
  apply (div_lt_iff₀ (zero_lt_one.trans_le (l2_weight_denominator_ge_one μ hw'))).2
  apply lt_of_le_of_ne
  · linarith [weighted_shift_le_supportProfile f hw' b]
  · intro he
    apply hnot
    filter_upwards [hw,supportProfile_maximizer_ae f w hw' hb he] with x hx hy
    exact le_antisymm (le_of_not_gt (fun h => (ne_of_lt hx.2) (hy.1 h)))
      (le_of_not_gt (fun h => (ne_of_gt hx.1) (hy.2 h)))

variable {ι : Type*} [Fintype ι] [ProperSpace (StrongDual ℝ (ι → ℝ))]

theorem l2MomentVector_mem_interior_of_strict_weight (f : ι → Lp ℝ 2 μ) (w : Lp ℝ 2 μ)
    {R : ℝ} (hR : 1 ≤ R) (hw : ∀ᵐ x ∂μ, 1 < w x ∧ w x < R)
    (hnot : ∀ l : StrongDual ℝ (ι → ℝ), ‖l‖ = 1 → ∀ b : ℝ,
      ¬ (fun x => l2LinearObservable f l x) =ᵐ[μ] (fun _ => b)) :
    l2MomentVector μ f w ∈ interior (l2MomentBody μ R f) := by
  refine mem_interior_of_strict_unit_compactSupport (compact_l2MomentBody μ R f)
    (l2MomentBody_nonempty μ hR f) (convex_l2MomentBody μ R f) ?_
  intro l hl
  rw [dual_l2MomentVector]
  exact strict_weight_lt_profile_root (l2LinearObservable f l) w hw (hnot l hl _)
    (supportProfile_compactSupport_l2MomentBody f hR l)

end Paper

