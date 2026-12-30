import Paper.NormalZeroRisk
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace Paper

abbrev NormalParameter := Set.Icc (-1 : ℝ) 1

abbrev NormalBoundedRule :=
  {d : ℝ → ℝ // Measurable d ∧ ∀ z, d z ∈ NormalParameter}

private noncomputable def clipNormal (z : ℝ) : ℝ := max (-1 : ℝ) (min 1 z)

private theorem clipNormal_mem (z : ℝ) : clipNormal z ∈ NormalParameter := by
  simp only [clipNormal, NormalParameter, Set.mem_Icc]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem clipNormal_sq_le (z : ℝ) (θ : NormalParameter) :
    (clipNormal z - θ.val)^2 ≤ (z - θ.val)^2 := by
  unfold clipNormal
  have hθ₀ := θ.property.1
  have hθ₁ := θ.property.2
  rcases le_total z (-1 : ℝ) with hz | hz
  · rw [min_eq_right (hz.trans (by norm_num)), max_eq_left hz]
    have h₀ : 0 ≤ θ.val - -1 := by linarith
    have hl : θ.val - -1 ≤ θ.val - z := by linarith
    nlinarith only [pow_le_pow_left₀ h₀ hl 2]
  · rcases le_total z (1 : ℝ) with hz₁ | hz₁
    · rw [min_eq_right hz₁, max_eq_right hz]
    · rw [min_eq_left hz₁, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
      exact pow_le_pow_left₀ (sub_nonneg.2 hθ₁) (sub_le_sub_right hz₁ _) 2

theorem normalBoundedLoss_le_four {x : ℝ} (hx : x ∈ NormalParameter) (θ : NormalParameter) :
    (x - θ.val)^2 ≤ 4 := by
  have h : |x - θ.val| ≤ 2 := abs_le.2
    ⟨by linarith [hx.1, θ.property.2], by linarith [hx.2, θ.property.1]⟩
  simpa only [sq_abs, show (2 : ℝ)^2 = 4 by norm_num] using
    pow_le_pow_left₀ (abs_nonneg (x - θ.val)) h 2

noncomputable def normalClippedRisk (b : ℝ) (d : NormalBoundedRule)
    (θ : NormalParameter) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((d.val z - θ.val)^2) ∂gaussianReal (b * θ.val) 1

noncomputable def normalClippedValue (b : ℝ) : ℝ≥0∞ :=
  ⨅ d : NormalBoundedRule, ⨆ θ : NormalParameter, normalClippedRisk b d θ

theorem normalMinimax_eq_clippedValue (b : ℝ) :
    normalMinimax b = (normalClippedValue b).toReal := by
  let A := {d : ℝ → ℝ // Measurable d}
  let loss (d : A) (θ : NormalParameter) : ℝ≥0∞ :=
    ∫⁻ z, ENNReal.ofReal ((d.val z-θ.val)^2) ∂gaussianReal (b*θ.val) 1
  have heq : (⨅ d : A, ⨆ θ, loss d θ) = normalClippedValue b := by
    unfold normalClippedValue
    apply le_antisymm
    · apply le_iInf
      intro d
      exact iInf_le (fun d : A => ⨆ θ, loss d θ) ⟨d.val,d.property.1⟩
    · apply le_iInf
      intro d
      let dc : NormalBoundedRule := ⟨fun z => clipNormal (d.val z),
        ⟨by unfold clipNormal; exact measurable_const.max (measurable_const.min d.property),
          fun z => clipNormal_mem _⟩⟩
      refine (iInf_le (fun d : NormalBoundedRule => ⨆ θ, normalClippedRisk b d θ) dc).trans ?_
      apply iSup_le
      intro θ
      have h : normalClippedRisk b dc θ ≤ loss d θ :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (clipNormal_sq_le (d.val z) θ)
      exact h.trans (le_iSup (loss d) θ)
  exact congrArg ENNReal.toReal heq

theorem normalClippedValue_le_four (b : ℝ) : normalClippedValue b ≤ 4 := by
  let d : NormalBoundedRule := ⟨fun _ => 0, measurable_const, fun _ => by constructor <;> norm_num⟩
  refine (iInf_le _ d).trans (iSup_le fun θ => ?_)
  have h (z : ℝ) : ENNReal.ofReal ((d.val z - θ.val)^2) ≤ 4 := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (normalBoundedLoss_le_four (d.property.2 z) θ)
  exact (lintegral_mono h).trans_eq (by simp)

theorem normalBounded_loss_integrable (d : NormalBoundedRule) (θ : NormalParameter)
    {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Integrable (fun z => (d.val z - θ.val)^2) μ := by
  refine Integrable.of_bound ((d.property.1.sub_const _).pow_const _).aestronglyMeasurable 4
    (Eventually.of_forall fun z => ?_)
  simpa [Real.norm_eq_abs] using normalBoundedLoss_le_four (d.property.2 z) θ

theorem normalClippedRisk_as_real (b : ℝ) (d : NormalBoundedRule) (θ : NormalParameter) :
    normalClippedRisk b d θ =
      ENNReal.ofReal (∫ z, (d.val z - θ.val)^2 ∂gaussianReal (b*θ.val) 1) := by
  unfold normalClippedRisk
  symm
  exact ofReal_integral_eq_lintegral_ofReal
    (normalBounded_loss_integrable d θ)
    (Eventually.of_forall fun _ => sq_nonneg _)

theorem normalMinimax_le_of_boundedRule (b W : ℝ) (d : ℝ → ℝ) (hd : Measurable d)
    (hRange : ∀ z, d z ∈ Set.Icc (-1 : ℝ) 1)
    (hRisk : ∀ θ : Set.Icc (-1 : ℝ) 1,
      (∫ z, (d z - θ.val)^2 ∂gaussianReal (b*θ.val) 1) ≤ W) :
    normalMinimax b ≤ W := by
  let d' : NormalBoundedRule := ⟨d,hd,hRange⟩
  have hW : 0 ≤ W := (integral_nonneg (fun z => sq_nonneg (d z - (0 : ℝ)))).trans
    (hRisk ⟨0, by constructor <;> norm_num⟩)
  have hValue : normalClippedValue b ≤ ENNReal.ofReal W := by
    refine (iInf_le (fun d'' : NormalBoundedRule => ⨆ θ, normalClippedRisk b d'' θ) d').trans ?_
    apply iSup_le
    intro θ
    rw [normalClippedRisk_as_real]
    exact ENNReal.ofReal_le_ofReal (hRisk θ)
  rw [normalMinimax_eq_clippedValue, ← ENNReal.toReal_ofReal hW]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hValue

theorem exists_boundedRule_normalMinimax_risk_le_add (b η : ℝ) (hη : 0 < η) :
    ∃ d : ℝ → ℝ, Measurable d ∧ (∀ z, d z ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ θ : Set.Icc (-1 : ℝ) 1,
        (∫ z, (d z - θ.val)^2 ∂gaussianReal (b*θ.val) 1) ≤ normalMinimax b + η := by
  have hFinite : normalClippedValue b ≠ ⊤ :=
    ((normalClippedValue_le_four b).trans_lt (by norm_num)).ne
  have hInf : normalClippedValue b < normalClippedValue b + ENNReal.ofReal η :=
    ENNReal.lt_add_right hFinite (ENNReal.ofReal_pos.2 hη).ne'
  obtain ⟨d,hd⟩ := iInf_lt_iff.1 (show (⨅ d : NormalBoundedRule, ⨆ θ, normalClippedRisk b d θ) < _ from hInf)
  refine ⟨d.val,d.property.1,d.property.2,?_⟩
  intro θ
  have h := (le_iSup (normalClippedRisk b d) θ).trans hd.le
  rw [normalClippedRisk_as_real] at h
  have hTo := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hFinite,ENNReal.ofReal_ne_top⟩) h
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun z => sq_nonneg _)), ENNReal.toReal_add hFinite ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hη.le, ← normalMinimax_eq_clippedValue] at hTo
  exact hTo

end Paper
