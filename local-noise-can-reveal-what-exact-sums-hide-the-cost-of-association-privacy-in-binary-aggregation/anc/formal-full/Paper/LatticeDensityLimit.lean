import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false

namespace Paper

open Filter MeasureTheory
open scoped Topology

theorem tendsto_integral_abs_sub_of_tendsto_ae_of_normalized {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (f : ℕ → α → ℝ) (g : α → ℝ)
    (hf : ∀ᶠ j in atTop, Integrable (f j) μ)
    (hg : Integrable g μ) (hfp : ∀ᶠ j in atTop, ∀ᵐ x ∂μ, 0 ≤ f j x)
    (hgp : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hfn : ∀ᶠ j in atTop, (∫ x, f j x ∂μ) = ∫ x, g x ∂μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (g x))) :
    Tendsto (fun j => ∫ x, |f j x-g x| ∂μ) atTop (𝓝 0) := by
  let G := ∫ x, g x ∂μ
  let b (j : ℕ) (x : α) := min (f j x) (g x)
  have hm : ∀ᶠ j in atTop, AEStronglyMeasurable (b j) μ := by
    filter_upwards [hf] with j hj
    have hh : b j = fun x => (f j x + g x - |f j x - g x|)*(2 : ℝ)⁻¹ := by
      funext x
      unfold b
      by_cases h : f j x ≤ g x
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · have h := le_of_not_ge h
        rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    rw [hh]
    exact ((hj.aestronglyMeasurable.add hg.aestronglyMeasurable).sub
      ((hj.aestronglyMeasurable.sub hg.aestronglyMeasurable).norm)).mul
      aestronglyMeasurable_const
  have hb : ∀ᶠ j in atTop, ∀ᵐ x ∂μ, ‖b j x‖ ≤ g x := by
    filter_upwards [hfp] with j hj
    filter_upwards [hj,hgp] with x h₁ h₂
    rw [Real.norm_of_nonneg (le_min h₁ h₂)]
    exact min_le_right _ _
  have hl : ∀ᵐ x ∂μ, Tendsto (fun j => b j x) atTop (𝓝 (g x)) := by
    filter_upwards [hlim] with x hx
    simpa only [min_self] using hx.min (tendsto_const_nhds (x := g x))
  have ht : Tendsto (fun j => ∫ x, b j x ∂μ) atTop (𝓝 G) :=
    tendsto_integral_filter_of_dominated_convergence (fun x => g x) hm hb hg hl
  have H : Tendsto (fun j => G+G-2*∫ x, b j x ∂μ) atTop (𝓝 0) := by
    have ht' := (tendsto_const_nhds (x := G+G)).sub (ht.const_mul 2)
    rwa [show G+G-2*G = 0 by ring] at ht'
  refine H.congr' ?_
  filter_upwards [hf,hm,hb,hfn] with j hji hjm hjb hjN
  have hi := hg.mono' hjm hjb
  have he (x : α) : |f j x - g x| = f j x + g x - 2*b j x := by
    unfold b
    by_cases h : f j x ≤ g x
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · have h := le_of_not_ge h
      rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [he]
  change G+G-2*∫ x, b j x ∂μ = ∫ x, (f j+g) x - (fun y => 2*b j y) x ∂μ
  rw [integral_sub (hji.add hg) (hi.const_mul 2)]
  change _ = (∫ x, f j x + g x ∂μ) - (∫ x, 2*b j x ∂μ)
  rw [integral_add hji hg, integral_const_mul, hjN]

end Paper
