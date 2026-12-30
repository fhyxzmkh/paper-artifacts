import Paper.L2MomentBody

set_option autoImplicit false

namespace Paper

open MeasureTheory Set
open scoped RealInnerProductSpace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

noncomputable def supportProfile (μ : Measure α) (R : ℝ) (f : α → ℝ) (b : ℝ) : ℝ :=
  ∫ x, f x-b+(R-1)*max (f x-b) 0 ∂μ

theorem supportProfile_integrable (f : Lp ℝ 2 μ) (R b : ℝ) :
    Integrable (fun x => f x-b+(R-1)*max (f x-b) 0) μ := by
  have hf : Integrable (fun x => f x) μ := (Lp.memLp f).integrable (by norm_num)
  have h₁ : Integrable (fun x => f x-b) μ := hf.sub (integrable_const b)
  have h₂ : MemLp (fun x => f x-b) 2 μ := (Lp.memLp f).sub (memLp_const b)
  exact h₁.add ((h₂.pos_part.integrable (by norm_num)).const_mul (R-1))

theorem supportProfile_strict_decrease (f : Lp ℝ 2 μ) {R b c : ℝ} (hR : 1 ≤ R) (hbc : b ≤ c) :
    supportProfile μ R f c ≤ supportProfile μ R f b-(c-b) := by
  unfold supportProfile
  have hconst : (∫ _ : α, c-b ∂μ) = c-b := by simp
  rw [← hconst, ← integral_sub (supportProfile_integrable f R b) (integrable_const _)]
  apply integral_mono (supportProfile_integrable f R c) ((supportProfile_integrable f R b).sub (integrable_const _))
  intro x
  change f x-c+(R-1)*max (f x-c) 0 ≤ f x-b+(R-1)*max (f x-b) 0-(c-b)
  have h : max (f x-c) 0 ≤ max (f x-b) 0 := max_le_max (by linarith) le_rfl
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hR)]

private noncomputable def thresholdWeight (R b : ℝ) (f : α → ℝ) : α → ℝ :=
  fun x => if b < f x then R else 1

omit [IsProbabilityMeasure μ] in
private theorem thresholdWeight_measurable (f : Lp ℝ 2 μ) (R b : ℝ) :
    Measurable (thresholdWeight R b f) :=
  Measurable.ite (measurableSet_lt measurable_const (f : α →ₘ[μ] ℝ).stronglyMeasurable.measurable)
    measurable_const measurable_const

private theorem thresholdWeight_memLp (f : Lp ℝ 2 μ) {R : ℝ} (hR : 1 ≤ R) (b : ℝ) :
    MemLp (thresholdWeight R b f) 2 μ := by
  apply MemLp.of_bound (thresholdWeight_measurable f R b).aestronglyMeasurable R
  exact Filter.Eventually.of_forall fun x => by
    unfold thresholdWeight
    split
    · rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hR)]
    · simpa using hR

private noncomputable def thresholdWeightL2 (f : Lp ℝ 2 μ) {R : ℝ} (hR : 1 ≤ R) (b : ℝ) :
    Lp ℝ 2 μ :=
  (thresholdWeight_memLp f hR b).toLp _

private theorem thresholdWeightL2_mem_box (f : Lp ℝ 2 μ) {R : ℝ} (hR : 1 ≤ R) (b : ℝ) :
    thresholdWeightL2 f hR b ∈ l2WeightBox μ R := by
  filter_upwards [(thresholdWeight_memLp f hR b).coeFn_toLp] with x hx
  change thresholdWeightL2 f hR b x ∈ Icc (1 : ℝ) R
  rw [show thresholdWeightL2 f hR b x = thresholdWeight R b f x from hx]
  unfold thresholdWeight
  split <;> simp [hR]


private theorem weighted_shift_ae (f w : Lp ℝ 2 μ) (b : ℝ) :
    (fun x => (f x-b)*w x) =ᵐ[μ] fun x => ⟪(f-b • constL2 μ 1) x,w x⟫ := by
  filter_upwards [Lp.coeFn_sub f (b • constL2 μ 1), Lp.coeFn_smul b (constL2 μ 1), coe_constL2 μ 1]
    with x hs hb hx
  rw [hs,Pi.sub_apply,hb,Pi.smul_apply,hx,realScalar_inner,smul_eq_mul,mul_one]

theorem l2_weighted_shift_integral (f w : Lp ℝ 2 μ) (b : ℝ) :
    (∫ x, (f x-b)*w x ∂μ) = ⟪f,w⟫-b*⟪constL2 μ 1,w⟫ := by
  rw [integral_congr_ae (weighted_shift_ae f w b), ← L2.inner_def, inner_sub_left, real_inner_smul_left]

theorem l2_weighted_shift_integrable (f w : Lp ℝ 2 μ) (b : ℝ) :
    Integrable (fun x => (f x-b)*w x) μ :=
  (L2.integrable_inner (f-b • constL2 μ 1) w).congr (weighted_shift_ae f w b).symm

theorem weighted_shift_le_supportProfile (f : Lp ℝ 2 μ) {w : Lp ℝ 2 μ} {R : ℝ}
    (hw : w ∈ l2WeightBox μ R) (b : ℝ) :
    ⟪f,w⟫-b*⟪constL2 μ 1,w⟫ ≤ supportProfile μ R f b := by
  rw [← l2_weighted_shift_integral]
  apply integral_mono_ae (l2_weighted_shift_integrable f w b) (supportProfile_integrable f R b)
  filter_upwards [hw] with x hx
  by_cases hx' : b ≤ f x
  · rw [max_eq_left (sub_nonneg.mpr hx')]
    nlinarith [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr hx')]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hx')),mul_zero,add_zero]
    simpa using (mul_le_mul_of_nonpos_left hx.1 (sub_nonpos.mpr (le_of_not_ge hx')))

private theorem weighted_shift_thresholdWeight_eq_supportProfile (f : Lp ℝ 2 μ) {R : ℝ}
    (hR : 1 ≤ R) (b : ℝ) :
    ⟪f,thresholdWeightL2 f hR b⟫-b*⟪constL2 μ 1,thresholdWeightL2 f hR b⟫ =
      supportProfile μ R f b := by
  rw [← l2_weighted_shift_integral]
  apply integral_congr_ae
  filter_upwards [(thresholdWeight_memLp f hR b).coeFn_toLp] with x hx
  rw [show thresholdWeightL2 f hR b x = thresholdWeight R b f x from hx]
  by_cases hf : b < f x
  · rw [thresholdWeight,ite_eq_left hf,max_eq_left (sub_nonneg.mpr hf.le)]
    ring
  · rw [thresholdWeight,ite_eq_right hf,max_eq_right (sub_nonpos.mpr (le_of_not_gt hf)),mul_one,mul_zero,add_zero]

/-- Normalized weighted support is exactly the unique zero of the unnormalized profile. -/
theorem supportProfile_eq_zero_iff_isGreatest (f : Lp ℝ 2 μ) {R : ℝ} (hR : 1 ≤ R) (b : ℝ) :
    supportProfile μ R f b = 0 ↔
      IsGreatest ((fun w : Lp ℝ 2 μ => ⟪f,w⟫ / ⟪constL2 μ 1,w⟫) '' l2WeightBox μ R) b := by
  constructor
  · intro hb
    let w := thresholdWeightL2 f hR b
    have hw := thresholdWeightL2_mem_box f hR b
    have hd := zero_lt_one.trans_le (l2_weight_denominator_ge_one μ hw)
    refine ⟨⟨w,hw,(div_eq_iff hd.ne').2 ?_⟩,?_⟩
    · have he := weighted_shift_thresholdWeight_eq_supportProfile f hR b
      change ⟪f,w⟫-b*⟪constL2 μ 1,w⟫ = _ at he
      linarith
    · rintro _ ⟨v,hv,rfl⟩
      refine (div_le_iff₀ (zero_lt_one.trans_le (l2_weight_denominator_ge_one μ hv))).2 ?_
      linarith [weighted_shift_le_supportProfile f hv b]
  · rintro ⟨⟨w,hw,rfl⟩,hout⟩
    let b := ⟪f,w⟫ / ⟪constL2 μ 1,w⟫
    let v := thresholdWeightL2 f hR b
    have hd := zero_lt_one.trans_le (l2_weight_denominator_ge_one μ hw)
    have hv := thresholdWeightL2_mem_box f hR b
    have hdv := zero_lt_one.trans_le (l2_weight_denominator_ge_one μ hv)
    change supportProfile μ R f b = 0
    apply le_antisymm
    · have h := (div_le_iff₀ hdv).1 (hout ⟨v,hv,rfl⟩)
      rw [← weighted_shift_thresholdWeight_eq_supportProfile f hR b]
      linarith
    · refine le_trans ?_ (weighted_shift_le_supportProfile f hw b)
      unfold b
      rw [div_mul_cancel₀ _ hd.ne',sub_self]


theorem abs_sub_le_abs_supportProfile_of_root (f : Lp ℝ 2 μ) {R r b : ℝ}
    (hR : 1 ≤ R) (hr : supportProfile μ R f r = 0) :
    |r-b| ≤ |supportProfile μ R f b| := by
  by_cases h : b ≤ r
  · have hdec := supportProfile_strict_decrease f hR h
    rw [hr] at hdec
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (by linarith : r-b ≤ supportProfile μ R f b).trans (le_abs_self _)
  · have hrb : r ≤ b := le_of_not_ge h
    have hdec := supportProfile_strict_decrease f hR hrb
    rw [hr] at hdec
    rw [abs_of_nonpos (sub_nonpos.mpr hrb)]
    exact (by linarith : -(r-b) ≤ -supportProfile μ R f b).trans (neg_le_abs _)

end Paper

