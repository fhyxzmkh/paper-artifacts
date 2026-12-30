import Paper.NormalMinimaxBounded
import Paper.GaussianSmoothing
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace Paper

private theorem integral_sq_ge_sq_integral_probability {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : Integrable f P) (hfsq : Integrable (fun x => (f x)^2) P) :
    (∫ x, f x ∂P)^2 ≤ ∫ x, (f x)^2 ∂P := by
  let m := ∫ x, f x ∂P
  have h : 0 ≤ ∫ x, (f x - m)^2 ∂P := integral_nonneg fun x => sq_nonneg _
  let g (x : Ω) := (f x)^2 - (2*m)*f x
  have hg : Integrable g P := hfsq.sub (hf.const_mul _)
  have hEq : (fun x => (f x - m)^2) = fun x => g x + m^2 := by
    funext x
    unfold g
    ring
  have hgInt : (∫ x, g x ∂P) = (∫ x, (f x)^2 ∂P) - ∫ x, (2*m)*f x ∂P :=
    integral_sub hfsq (hf.const_mul _)
  rw [hEq, integral_add hg (integrable_const (m^2)), hgInt, integral_const_mul, integral_const] at h
  change m^2 ≤ _
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
  change 0 ≤ (∫ x, (f x)^2 ∂P) - (2*m)*m + m^2 at h
  nlinarith only [h]

private theorem gaussian_add_independent_noise (m c s : ℝ) (hs : c^2+s^2=1) :
    ((gaussianReal m 1).prod (gaussianReal 0 1)).map (fun p : ℝ×ℝ => c*p.1+s*p.2) =
      gaussianReal (c*m) 1 := by
  let γ := gaussianReal 0 1
  let f (p : ℝ × ℝ) := c*p.1+s*p.2
  let g := Prod.map (fun z : ℝ => z+m) (id : ℝ→ℝ)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hw : (γ.prod γ).map g = (gaussianReal m 1).prod γ := by
    unfold g γ
    have hf' : Measurable (fun z : ℝ => z+m) := by fun_prop
    rw [← Measure.map_prod_map _ _ hf' measurable_id, gaussianReal_map_add_const, Measure.map_id]
    simp
  change ((gaussianReal m 1).prod γ).map f = _
  rw [← hw, Measure.map_map hf hg]
  have hEq : f ∘ g = (fun z : ℝ => z+c*m) ∘ f := by
    funext x
    dsimp [f, g]
    ring
  rw [hEq, ← Measure.map_map (by fun_prop) hf]
  rw [show (γ.prod γ).map f = γ from standardGaussian_pair_linear_map c s hs]
  unfold γ
  rw [gaussianReal_map_add_const, zero_add]

private theorem normalClippedValue_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    normalClippedValue b ≤ normalClippedValue a := by
  by_cases hb : b = 0
  · have he : a = b := le_antisymm hab (by simpa [hb] using ha)
    rw [he]
  have hb₀ : 0 < b := lt_of_le_of_ne ((show 0 ≤ a from ha).trans hab) (Ne.symm hb)
  let c := a / b
  let s := Real.sqrt (1-c^2)
  let γ := gaussianReal 0 1
  have hc₀ : 0 ≤ c := div_nonneg ha hb₀.le
  have hc₁ : c ≤ 1 := (div_le_one₀ hb₀).2 hab
  have hs₀ : 0 ≤ 1-c^2 := sub_nonneg.mpr (by nlinarith [mul_nonneg hc₀ (sub_nonneg.2 hc₁)])
  have hs : c^2+s^2=1 := by unfold s; rw [Real.sq_sqrt hs₀]; ring
  have hcb : c*b=a := div_mul_cancel₀ _ hb
  unfold normalClippedValue
  apply le_iInf
  intro d
  let f (p : ℝ × ℝ) := c*p.1+s*p.2
  have hf : Measurable f := by unfold f; fun_prop
  let e (z : ℝ) := ∫ w, d.val (f (z,w)) ∂γ
  have he_meas : Measurable e :=
    ((d.property.1.comp hf).stronglyMeasurable.integral_prod_right' (ν := γ)).measurable
  have he_int (z : ℝ) : Integrable (fun w => d.val (f (z,w))) γ := by
    have hm : Measurable (fun w => d.val (f (z,w))) :=
      d.property.1.comp (by fun_prop : Measurable (fun w => f (z,w)))
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun w => ?_)
    exact abs_le.2 (d.property.2 _)
  have he_range (z : ℝ) : e z ∈ NormalParameter := by
    constructor
    · have hh := integral_mono (integrable_const (-1 : ℝ)) (he_int z) (fun w => (d.property.2 _).1)
      simpa [γ, e] using hh
    · have hh := integral_mono (he_int z) (integrable_const (1 : ℝ)) (fun w => (d.property.2 _).2)
      simpa [γ, e] using hh
  let e' : NormalBoundedRule := ⟨e,he_meas,he_range⟩
  refine (iInf_le (fun r : NormalBoundedRule => ⨆ θ, normalClippedRisk b r θ) e').trans (iSup_le fun θ => ?_)
  have hLaw : ((gaussianReal (b*θ.val) 1).prod γ).map f = gaussianReal (a*θ.val) 1 := by
    rw [show a * θ.val = c * (b*θ.val) by rw [← mul_assoc, hcb]]
    exact gaussian_add_independent_noise _ _ _ hs
  let loss (x : ℝ) := (d.val x - θ.val)^2
  have hLoss : Measurable loss := (d.property.1.sub_const _).pow_const _
  have hBound (x : ℝ) : ‖loss x‖ ≤ 4 := by
    simpa [loss, Real.norm_eq_abs] using normalBoundedLoss_le_four (d.property.2 x) θ
  have hLossProd : Integrable (loss ∘ f) ((gaussianReal (b*θ.val) 1).prod γ) :=
    Integrable.of_bound (hLoss.comp hf).aestronglyMeasurable 4 (Eventually.of_forall fun p => hBound (f p))
  have hJensen (z : ℝ) : (e z - θ.val)^2 ≤ ∫ w, loss (f (z,w)) ∂γ := by
    have hLocal₁ : Integrable (fun w => d.val (f (z,w)) - θ.val) γ := (he_int z).sub (integrable_const _)
    have hLocal₂ : Integrable (fun w => loss (f (z,w))) γ := by
      have hm : Measurable (fun w => loss (f (z,w))) := by fun_prop
      exact Integrable.of_bound hm.aestronglyMeasurable 4 (Eventually.of_forall fun w => hBound _)
    have h := integral_sq_ge_sq_integral_probability hLocal₁ hLocal₂
    rw [integral_sub (he_int z) (integrable_const _), integral_const] at h
    simpa [e, γ] using h
  have hRisk : (∫ z, (e z - θ.val)^2 ∂gaussianReal (b*θ.val) 1) ≤
      ∫ x, loss x ∂gaussianReal (a*θ.val) 1 := by
    calc
      _ ≤ ∫ z, ∫ w, loss (f (z,w)) ∂γ ∂gaussianReal (b*θ.val) 1 :=
        integral_mono (normalBounded_loss_integrable e' θ) hLossProd.integral_prod_left hJensen
      _ = ∫ p, loss (f p) ∂((gaussianReal (b*θ.val) 1).prod γ) := (integral_prod _ hLossProd).symm
      _ = _ := by
        rw [← integral_map hf.aemeasurable hLoss.aestronglyMeasurable, hLaw]
  have hCompare : normalClippedRisk b e' θ ≤ normalClippedRisk a d θ := by
    simp only [normalClippedRisk_as_real]
    exact ENNReal.ofReal_le_ofReal hRisk
  exact hCompare.trans (le_iSup (normalClippedRisk a d) θ)

theorem normalMinimax_antitoneOn_nonneg : AntitoneOn normalMinimax (Ici (0 : ℝ)) := by
  intro a ha b _ hab
  rw [normalMinimax_eq_clippedValue, normalMinimax_eq_clippedValue]
  exact ENNReal.toReal_mono ((normalClippedValue_le_four a).trans_lt (by norm_num)).ne
    (normalClippedValue_anti ha hab)

end Paper
