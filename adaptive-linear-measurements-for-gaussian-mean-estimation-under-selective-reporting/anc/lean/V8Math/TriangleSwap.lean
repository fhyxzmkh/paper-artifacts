import V8Math.CircleEnergy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

abbrev positiveAxis := (volume : Measure ℝ).restrict (Set.Ioi 0)

theorem positive_integral_lt (f : ℝ → ℝ) (r : ℝ) :
    (∫ u in Iio r, f u ∂positiveAxis) = ∫ u in Ioo (0:ℝ) r, f u := by
  rw [positiveAxis,Measure.restrict_restrict measurableSet_Iio,
    Set.inter_comm,Set.Ioi_inter_Iio]

theorem positive_integral_gt (f : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    (∫ r in Ioi u, f r ∂positiveAxis) = ∫ r in Ioi u, f r := by
  rw [positiveAxis,Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Ioi_subset_Ioi hu.le)]

/-- Exchange integration on the strict triangle 0 < u < r. One outer
    integral and the bounded inner intervals suffice for integrability. -/
theorem positive_triangle {f g : ℝ → ℝ} (mf : Measurable f) (mg : Measurable g)
    (hf : ∀ x, 0 < x → 0 ≤ f x) (hg : ∀ x, 0 < x → 0 ≤ g x)
    (hi : ∀ r, 0 < r → IntegrableOn g (Ioo 0 r))
    (ho : Integrable (fun r => f r * ∫ u in Ioo (0:ℝ) r, g u) positiveAxis) :
    Integrable (fun u => g u * ∫ r in Ioi u, f r) positiveAxis ∧
    (∫ r, f r * (∫ u in Ioo (0:ℝ) r, g u) ∂positiveAxis) =
      ∫ u, g u * (∫ r in Ioi u, f r) ∂positiveAxis := by
  let F := fun p : ℝ × ℝ => if p.2 < p.1 then f p.1 * g p.2 else 0
  have mF : Measurable F := Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    ((mf.comp measurable_fst).mul (mg.comp measurable_snd)) measurable_const
  have hleft (r : ℝ) : (∫ u, F (r,u) ∂positiveAxis) = f r * ∫ u in Ioo (0:ℝ) r, g u := by
    have e : (fun u => F (r,u)) = (Iio r).indicator (fun u => f r * g u) := rfl
    rw [e,integral_indicator measurableSet_Iio,integral_const_mul,positive_integral_lt]
  have hright : (fun u => ∫ r, F (r,u) ∂positiveAxis) =ᵐ[positiveAxis]
      (fun u => g u*(∫ r in Ioi u, f r)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with u hu
    have e : (fun r => F (r,u)) = (Ioi u).indicator (fun r => f r * g u) := rfl
    rw [e,integral_indicator measurableSet_Ioi,integral_mul_const,positive_integral_gt f hu,mul_comm]
  have hp : ∀ᵐ x ∂positiveAxis, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hF : Integrable F (positiveAxis.prod positiveAxis) := by
    apply (integrable_prod_iff mF.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hp] with r hr
      change Integrable ((Iio r).indicator (fun u => f r * g u)) positiveAxis
      rw [integrable_indicator_iff measurableSet_Iio]
      unfold IntegrableOn positiveAxis
      rw [Measure.restrict_restrict measurableSet_Iio,Set.inter_comm,Set.Ioi_inter_Iio]
      exact (hi r hr).const_mul (f r)
    · apply ho.congr
      filter_upwards [hp] with r hr
      rw [← hleft r]
      apply integral_congr_ae
      filter_upwards [hp] with u hu
      have hnn : 0 ≤ F (r,u) := by
        unfold F
        split <;> first | exact le_rfl | exact mul_nonneg (hf r hr) (hg u hu)
      exact (Real.norm_of_nonneg hnn).symm
  refine ⟨hF.integral_prod_right.congr hright,?_⟩
  have e := (integral_prod _ hF).symm.trans (integral_prod_symm _ hF)
  simp_rw [hleft] at e
  exact e.trans (integral_congr_ae hright)

end
end V8.RealModel
