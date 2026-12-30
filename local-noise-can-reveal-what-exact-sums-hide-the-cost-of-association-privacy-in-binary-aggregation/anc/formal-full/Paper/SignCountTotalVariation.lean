import Paper.SignCountNormal
import Paper.NormalDensityTransfer

set_option autoImplicit false

namespace Paper

open MeasureTheory Filter
open scoped Topology

theorem density_event_difference_le_half_l1 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {p q : α → ℝ} (hp : Integrable p μ) (hq : Integrable q μ)
    (hNorm : (∫ x, p x ∂μ) = ∫ x, q x ∂μ) {s : Set α} (hs : MeasurableSet s) :
    |(∫ x in s, p x ∂μ)-(∫ x in s, q x ∂μ)| ≤ (∫ x, |p x-q x| ∂μ)/2 := by
  let f (x : α) := p x-q x
  have hInt : Integrable f μ := hp.sub hq
  have hZero : ∫ x, f x ∂μ = 0 := by
    unfold f
    rw [integral_sub hp hq,hNorm,sub_self]
  have hSum := integral_add_compl hs hInt
  have hAbs := integral_add_compl hs hInt.norm
  rw [hZero] at hSum
  have he : (∫ x in sᶜ, f x ∂μ) = -(∫ x in s, f x ∂μ) := by linarith only [hSum]
  have hA := norm_integral_le_integral_norm (μ := μ.restrict s) f
  have hB := norm_integral_le_integral_norm (μ := μ.restrict sᶜ) f
  rw [he, norm_neg] at hB
  rw [← integral_sub hp.integrableOn hq.integrableOn]
  change |∫ x in s, f x ∂μ| ≤ (∫ x, |f x| ∂μ)/2
  simp only [Real.norm_eq_abs] at hA hB hAbs
  linarith only [hA,hB,hAbs]

noncomputable def signCountNormalTV (n : ℕ) (m : Fin n → ℝ) : ℝ := signCountNormalL1 n m / 2

theorem signCountNormalTV_uniform {n : ℕ → ℕ} (u : ℕ → ℝ)
    (hn : Tendsto n atTop atTop) (hu : Tendsto u atTop (𝓝 0)) (hu₀ : ∀ j, 0 ≤ u j)
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ j in atTop, ∀ m : Fin (n j) → ℝ, (∀ i, |m i| ≤ u j) →
      signCountNormalTV (n j) m < τ := by
  filter_upwards [signCountNormalL1_uniform u hn hu hu₀ (show 0 < τ*2 by positivity)] with j hj
  intro m hm
  exact (div_lt_iff₀ (show (0 : ℝ) < 2 by norm_num)).2 (hj m hm)

end Paper
