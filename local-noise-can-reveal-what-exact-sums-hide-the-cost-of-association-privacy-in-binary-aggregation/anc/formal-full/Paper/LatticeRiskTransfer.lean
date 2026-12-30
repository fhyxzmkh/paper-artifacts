import Paper.LatticeJitterDensity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

set_option autoImplicit false

namespace Paper

open MeasureTheory

theorem bounded_loss_density_transfer {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p q loss : α → ℝ) (hp : Integrable p μ) (hq : Integrable q μ)
    (hloss : AEStronglyMeasurable loss μ) {L : ℝ} (_hL : 0 ≤ L)
    (hBound : ∀ᵐ z ∂μ, |loss z| ≤ L) :
    |(∫ z, p z * loss z ∂μ) - (∫ z, q z * loss z ∂μ)| ≤ L * ∫ z, |p z-q z| ∂μ := by
  have hInt (r : α → ℝ) (hr : Integrable r μ) : Integrable (fun z => r z*loss z) μ := by
    apply (hr.norm.const_mul L).mono' (hr.aestronglyMeasurable.mul hloss)
    filter_upwards [hBound] with z hz
    change ‖r z*loss z‖ ≤ L*‖r z‖
    rw [norm_mul, Real.norm_eq_abs (loss z), mul_comm L]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  rw [← integral_sub (hInt p hp) (hInt q hq)]
  have he (z : α) : p z * loss z - q z * loss z = (p z - q z)*loss z := by ring
  simp_rw [he, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  apply integral_mono_ae (hInt _ (hp.sub hq)).norm ((hp.sub hq).norm.const_mul L)
  filter_upwards [hBound] with z hz
  change ‖(p z-q z)*loss z‖ ≤ L*‖p z-q z‖
  rw [norm_mul, Real.norm_eq_abs (loss z), mul_comm L]
  exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)

theorem square_error_jitter_average_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : α → ℝ) (θ : ℝ) (hf : Integrable f μ)
    (hf₂ : Integrable (fun z => (f z-θ)^2) μ) :
    ((∫ z, f z ∂μ)-θ)^2 ≤ ∫ z, (f z-θ)^2 ∂μ := by
  let v (z : α) := f z-θ
  have hv : Integrable v μ := hf.sub (integrable_const θ)
  have hsq : ConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ => x^2) := even_two.convexOn_pow
  have hc : Continuous (fun x : ℝ => x^2) := continuous_id.pow 2
  have h := hsq.map_integral_le hc.continuousOn isClosed_univ
    (ae_of_all _ fun z : α => Set.mem_univ (v z)) hv hf₂
  have hh : ∫ z, v z ∂μ = (∫ z, f z ∂μ)-θ := by
    unfold v
    rw [integral_sub hf (integrable_const θ)]
    simp
  rwa [hh] at h

theorem square_error_jitter_count_average_le {α β : Type*} [Fintype α] [MeasurableSpace β]
    (p : α → ℝ) (hp : ∀ k, 0 ≤ p k) (noise : α → Measure β)
    (hProb : ∀ k, IsProbabilityMeasure (noise k)) (f : β → ℝ) (θ : ℝ)
    (hf : ∀ k, Integrable f (noise k)) (hf₂ : ∀ k, Integrable (fun z => (f z-θ)^2) (noise k)) :
    (∑ k, p k*((∫ z, f z ∂noise k)-θ)^2) ≤
      ∑ k, p k * ∫ z, (f z-θ)^2 ∂noise k := by
  refine Finset.sum_le_sum fun k _ => ?_
  let _ : IsProbabilityMeasure (noise k) := hProb k
  exact mul_le_mul_of_nonneg_left (square_error_jitter_average_le _ f θ (hf k) (hf₂ k)) (hp k)

end Paper
