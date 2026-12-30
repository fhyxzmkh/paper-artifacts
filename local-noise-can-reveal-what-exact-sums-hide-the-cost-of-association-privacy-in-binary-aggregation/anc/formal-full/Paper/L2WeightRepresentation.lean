import Paper.L2MomentBody

set_option autoImplicit false

namespace Paper

open MeasureTheory Set
open scoped RealInnerProductSpace

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

theorem integrable_of_weight_bounds {R : ℝ} {w : α → ℝ} (hw : Measurable w)
    (hb : ∀ x, w x ∈ Icc (1 : ℝ) R) : Integrable w μ := by
  exact (MemLp.of_bound (p := 1) hw.aestronglyMeasurable R (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (hb x).1)]
    exact (hb x).2)).integrable le_rfl

theorem strict_integral_of_weight_bounds {R : ℝ} {w : α → ℝ} (hw : Measurable w)
    (hb : ∀ x, w x ∈ Icc (1 : ℝ) R) (hn₁ : ¬ w =ᵐ[μ] (fun _ => 1))
    (hnR : ¬ w =ᵐ[μ] (fun _ => R)) :
    (∫ x, w x ∂μ) ∈ Ioo (1 : ℝ) R := by
  have hI := integrable_of_weight_bounds (μ := μ) hw hb
  have h1 : (∫ _ : α, (1 : ℝ) ∂μ) = 1 := by simp
  have hR' : (∫ _ : α, R ∂μ) = R := by simp
  have hlo : 1 ≤ ∫ x, w x ∂μ := by
    rw [← h1]
    exact integral_mono (integrable_const _) hI (fun x => (hb x).1)
  have hhi : (∫ x, w x ∂μ) ≤ R := by
    rw [← hR']
    exact integral_mono hI (integrable_const _) (fun x => (hb x).2)
  constructor
  · refine lt_of_le_of_ne hlo ?_
    intro h
    have he : (∫ x, w x-1 ∂μ) = 0 := by
      rw [integral_sub hI (integrable_const _),h1,← h,sub_self]
    have hg := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (hb x).1)
      (hI.sub (integrable_const _))).mp he
    apply hn₁
    filter_upwards [hg] with x hx
    exact sub_eq_zero.mp hx
  · refine lt_of_le_of_ne hhi ?_
    intro h
    have he : (∫ x, R-w x ∂μ) = 0 := by
      rw [integral_sub (integrable_const _) hI,hR',h,sub_self]
    have hg := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (hb x).2)
      ((integrable_const _).sub hI)).mp he
    apply hnR
    filter_upwards [hg] with x hx
    exact (sub_eq_zero.mp hx).symm

theorem l2MomentVector_eq_integrals (f : ι → Lp ℝ 2 μ) (w : Lp ℝ 2 μ) (j : ι) :
    l2MomentVector μ f w j = (∫ x, f j x*w x ∂μ)/(∫ x, w x ∂μ) := by
  unfold l2MomentVector
  rw [L2.inner_def,L2.inner_def]
  simp only [realScalar_inner]
  congr 1
  apply integral_congr_ae
  filter_upwards [coe_constL2 μ 1] with x hx
  rw [hx,one_mul]

theorem mem_l2MomentBody_iff_bounded_weight {R : ℝ} (hR : 1 ≤ R) (f : ι → Lp ℝ 2 μ)
    (v : ι → ℝ) :
    v ∈ l2MomentBody μ R f ↔
      ∃ w : α → ℝ, Measurable w ∧ (∀ x, w x ∈ Icc (1 : ℝ) R) ∧
        ∀ j, v j = (∫ x, f j x*w x ∂μ)/(∫ x, w x ∂μ) := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    let w' (x : α) := max 1 (min R (w x))
    have hb (x : α) : w' x ∈ Icc (1 : ℝ) R :=
      ⟨le_max_left _ _,max_le hR (min_le_left _ _)⟩
    have hmeas : Measurable w' :=
      measurable_const.max (measurable_const.min (w : α →ₘ[μ] ℝ).stronglyMeasurable.measurable)
    have he : (fun x => w x) =ᵐ[μ] w' := by
      filter_upwards [hw] with x hx
      dsimp [w']
      rw [min_eq_right hx.2,max_eq_right hx.1]
    refine ⟨w',hmeas,hb,?_⟩
    intro j
    rw [l2MomentVector_eq_integrals,integral_congr_ae he]
    congr 1
    apply integral_congr_ae
    exact he.mono fun x hx => congrArg (f j x * ·) hx
  · rintro ⟨w,hw,hb,hV⟩
    have hm : MemLp w 2 μ :=
      MemLp.of_bound hw.aestronglyMeasurable R (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (hb x).1)]
        exact (hb x).2)
    let w' := hm.toLp w
    have he := hm.coeFn_toLp
    have hw' : w' ∈ l2WeightBox μ R := he.mono (fun x hx => by
      change w' x ∈ Icc (1 : ℝ) R
      rw [hx]
      exact hb x)
    refine ⟨w',hw',?_⟩
    funext j
    rw [l2MomentVector_eq_integrals,hV j,integral_congr_ae he]
    congr 1
    apply integral_congr_ae
    exact he.mono fun x hx => congrArg (f j x * ·) hx

end Paper

