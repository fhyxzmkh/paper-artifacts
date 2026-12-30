import Paper.HilbertWeakCompact
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false

namespace Paper

open MeasureTheory Set Topology
open scoped RealInnerProductSpace

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}

noncomputable def constL2 (μ : Measure α) [IsFiniteMeasure μ] (c : ℝ) : Lp ℝ 2 μ :=
  (memLp_const c).toLp (fun _ : α => c)

theorem coe_constL2 (μ : Measure α) [IsFiniteMeasure μ] (c : ℝ) :
    (constL2 μ c : α → ℝ) =ᵐ[μ] fun _ => c :=
  (memLp_const c).coeFn_toLp

def l2WeightBox (μ : Measure α) (R : ℝ) : Set (Lp ℝ 2 μ) :=
  {w | ∀ᵐ x ∂μ, w x ∈ Icc (1 : ℝ) R}

theorem constL2_one_mem_l2WeightBox [IsFiniteMeasure μ] {R : ℝ} (hR : 1 ≤ R) :
    constL2 μ 1 ∈ l2WeightBox μ R := by
  filter_upwards [coe_constL2 μ 1] with x hx
  simp [hx,hR]

theorem convex_l2WeightBox (μ : Measure α) (R : ℝ) : Convex ℝ (l2WeightBox μ R) := by
  intro w hw z hz a b ha hb hab
  change ∀ᵐ x ∂μ, (a • w + b • z) x ∈ Icc (1 : ℝ) R
  filter_upwards [hw,hz,Lp.coeFn_add (a • w) (b • z),Lp.coeFn_smul a w,Lp.coeFn_smul b z]
    with x hx hy hsum haw hbz
  rw [hsum, Pi.add_apply, haw, hbz, Pi.smul_apply,Pi.smul_apply]
  exact (convex_Icc (1 : ℝ) R) hx hy ha hb hab

private theorem lpPosPart_eq_zero_iff {u : Lp ℝ 2 μ} :
    Lp.posPart u = 0 ↔ ∀ᵐ x ∂μ, u x ≤ 0 := by
  constructor
  · intro hu
    filter_upwards [Lp.coeFn_posPart u, Lp.coeFn_zero ℝ (2 : ENNReal) μ] with x hmax hzero
    have h : max (u x) 0 = 0 := hmax.symm.trans (by simpa only [hu, Pi.zero_apply] using hzero)
    exact max_eq_right_iff.mp h
  · intro hu
    apply Lp.ext
    filter_upwards [hu,Lp.coeFn_posPart u,Lp.coeFn_zero ℝ (2 : ENNReal) μ] with x h hmax hzero
    rw [hmax,max_eq_right h,hzero,Pi.zero_apply]

theorem isClosed_l2WeightBox (μ : Measure α) [IsFiniteMeasure μ] (R : ℝ) : IsClosed (l2WeightBox μ R) := by
  let lo := constL2 μ 1
  let hi := constL2 μ R
  have hset : l2WeightBox μ R =
      {w | Lp.posPart (lo-w) = 0} ∩ {w | Lp.posPart (w-hi) = 0} := by
    ext w
    change (∀ᵐ x ∂μ, 1 ≤ w x ∧ w x ≤ R) ↔ Lp.posPart (lo-w) = 0 ∧ Lp.posPart (w-hi) = 0
    rw [lpPosPart_eq_zero_iff,lpPosPart_eq_zero_iff,← Filter.eventually_and]
    have h₁ := Lp.coeFn_sub lo w
    have h₂ := Lp.coeFn_sub w hi
    apply Filter.eventually_congr
    filter_upwards [h₁,h₂,coe_constL2 μ 1,coe_constL2 μ R] with x ha hb hl hh
    rw [ha,hb,Pi.sub_apply,Pi.sub_apply,hl,hh,sub_nonpos,sub_nonpos]
  rw [hset]
  exact (isClosed_eq (Lp.continuous_posPart.comp (continuous_const.sub continuous_id)) continuous_const).inter
    (isClosed_eq (Lp.continuous_posPart.comp (continuous_id.sub continuous_const)) continuous_const)

theorem isBounded_l2WeightBox (μ : Measure α) [IsProbabilityMeasure μ] (R : ℝ) :
    Bornology.IsBounded (l2WeightBox μ R) := by
  have hball : Bornology.IsBounded (Metric.closedBall (0 : Lp ℝ 2 μ) (max 1 R)) :=
    Metric.isBounded_closedBall
  refine hball.subset ?_
  intro w hw
  rw [Metric.mem_closedBall,dist_zero_right]
  have hb := Lp.norm_le_of_ae_bound (f := w) (zero_le_one.trans (le_max_left 1 R)) (by
    filter_upwards [hw] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hx.1)]
    exact hx.2.trans (le_max_right _ _))
  simpa [measureUnivNNReal] using hb

theorem realScalar_inner (a b : ℝ) : ⟪a,b⟫ = a*b := by
  rw [RCLike.inner_apply']
  rfl

theorem l2_weight_denominator_ge_one (μ : Measure α) [IsProbabilityMeasure μ] {R : ℝ}
    {w : Lp ℝ 2 μ} (hw : w ∈ l2WeightBox μ R) : 1 ≤ ⟪constL2 μ 1, w⟫ := by
  change ∀ᵐ x ∂μ, w x ∈ Icc (1 : ℝ) R at hw
  have hi : Integrable (fun x => w x) μ := (Lp.memLp w).integrable (by norm_num)
  calc
    1 = ∫ _ : α, (1 : ℝ) ∂μ := by simp
    _ ≤ ∫ x, w x ∂μ := integral_mono_ae (integrable_const _) hi (hw.mono fun _ hx => hx.1)
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [coe_constL2 μ 1] with x hx
      simp [hx]

noncomputable def l2MomentVector (μ : Measure α) [IsFiniteMeasure μ] (f : ι → Lp ℝ 2 μ)
    (w : Lp ℝ 2 μ) : ι → ℝ :=
  fun j => ⟪f j, w⟫ / ⟪constL2 μ 1, w⟫

noncomputable def l2MomentBody (μ : Measure α) [IsFiniteMeasure μ] (R : ℝ) (f : ι → Lp ℝ 2 μ) :
    Set (ι → ℝ) :=
  l2MomentVector μ f '' l2WeightBox μ R

theorem compact_l2MomentBody (μ : Measure α) [IsProbabilityMeasure μ]
    (R : ℝ) (f : ι → Lp ℝ 2 μ) : IsCompact (l2MomentBody μ R f) := by
  let S := toWeakSpace ℝ (Lp ℝ 2 μ) '' l2WeightBox μ R
  let φ (v : WeakSpace ℝ (Lp ℝ 2 μ)) := l2MomentVector μ f ((toWeakSpace ℝ (Lp ℝ 2 μ)).symm v)
  have hs : IsCompact S := realHilbert_isCompact_toWeakSpace_image (isClosed_l2WeightBox μ R)
    (convex_l2WeightBox μ R) (isBounded_l2WeightBox μ R)
  have hcont (g : Lp ℝ 2 μ) :
      Continuous (fun v : WeakSpace ℝ (Lp ℝ 2 μ) => ⟪g, (toWeakSpace ℝ (Lp ℝ 2 μ)).symm v⟫) :=
    LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ (Lp ℝ 2 μ)) (innerSL ℝ g)
  have hφ : ContinuousOn φ S := by
    apply continuousOn_pi.mpr
    intro j
    refine (hcont (f j)).continuousOn.div (hcont (constL2 μ 1)).continuousOn ?_
    intro v hv
    obtain ⟨w,hw,rfl⟩ := hv
    exact (zero_lt_one.trans_le (l2_weight_denominator_ge_one μ hw)).ne'
  have he : φ '' S = l2MomentBody μ R f := by
    unfold S
    rw [image_image]
    rfl
  rw [← he]
  exact hs.image_of_continuousOn hφ

end Paper

