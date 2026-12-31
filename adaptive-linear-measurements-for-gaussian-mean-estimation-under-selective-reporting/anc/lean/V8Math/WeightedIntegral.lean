import V8Math.CapGreen

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g h : X → ℝ} {a b : ℝ}

theorem root_integrable_p (ha : 0 < a) (hf : Integrable f μ) (h0 : 0 ≤ᵐ[μ] f) :
    MemLp (fun x => f x ^ a) (ENNReal.ofReal a⁻¹) μ ∧
    (∫ x, (f x ^ a) ^ a⁻¹ ∂μ) = ∫ x, f x ∂μ := by
  constructor
  · have hi := (memLp_norm_rpow_iff hf.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top).mpr (memLp_one_iff_integrable.mpr hf)
    rw [one_div,← ENNReal.ofReal_inv_of_pos ha,ENNReal.toReal_ofReal ha.le] at hi
    apply hi.ae_eq
    filter_upwards [h0] with x hx
    exact congrArg (fun t : ℝ => t ^ a) (Real.norm_of_nonneg hx)
  · apply integral_congr_ae
    filter_upwards [h0] with x hx
    rw [← Real.rpow_mul hx,mul_inv_cancel₀ ha.ne',Real.rpow_one]

theorem weighted_integral (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1)
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[μ] g)
    (hle : ∀ᵐ x ∂μ, h x ≤ (f x)^a*(g x)^b) :
    (∫ x, h x ∂μ) ≤ (∫ x, f x ∂μ)^a*(∫ x, g x ∂μ)^b := by
  obtain ⟨hf',ef⟩ := root_integrable_p ha hf hf0
  obtain ⟨hg',eg⟩ := root_integrable_p hb hg hg0
  have hc := Real.HolderConjugate.inv_inv ha hb hab
  have := hc.ennrealOfReal
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (hf0.mono fun _ hu => Real.rpow_nonneg hu _) (hg0.mono fun _ hu => Real.rpow_nonneg hu _) hf' hg'
  rw [ef,eg,one_div,one_div,inv_inv,inv_inv] at h
  exact (integral_mono_ae hh (hf'.integrable_mul hg') hle).trans h

end
end V8.RealModel
