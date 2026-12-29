import ProductHeat
open Real MeasureTheory Set
namespace Polar
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ}

lemma curvature_bound (D : HeatData n) (a : ℝ) :
    ‖curvature D a‖ ≤ (n+1:ℝ) * D.N := by
  apply (norm_sum_le _ _).trans
  have bound (i : Fin (n+1)) :
      ‖∫ z, D.h i (a • z) ∂normals (n+1)‖ ≤ D.N := by
    simpa using norm_integral_le_of_norm_le_const
      (μ:=normals (n+1)) (f:=fun z => D.h i (a • z)) (ae_of_all _ fun _ => D.bh i _)
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)

def integrand (D : HeatData n) (p s : ℝ) := curvature D (√(s/p))/(2*p^2)

/-- A transcript may determine both the base point and the directions.
Only the second derivative envelope needs to be integrable over histories. -/
theorem averaged_heat (D : Ω → HeatData n) {p : ℝ} (hp : 0 < p)
    (joint : Measurable (fun z : Ω × ℝ => integrand (D z.1) p z.2))
    (env : Integrable (fun w => (D w).N) μ) :
    (∫ t in Ioc (0:ℝ) 1, ∫ w, integrand (D w) p t ∂μ) =
      ∫ w, expected (D w) (√(1/p))/p - (D w).f 0/p ∂μ := by
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  have hi : Integrable (fun z : Ω × ℝ => integrand (D z.1) p z.2) (μ.prod ν) := by
    refine (((env.const_mul (n+1:ℝ)).div_const (2*p^2)).comp_fst (ν:=ν)).mono'
      joint.aestronglyMeasurable ?_
    filter_upwards with z
    unfold integrand
    rw [norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ 2*p^2)]
    exact div_le_div_of_nonneg_right (curvature_bound _ _) (by positivity)
  rw [← integral_integral_swap (f:=fun w t => integrand (D w) p t) hi]
  apply integral_congr_ae
  filter_upwards with w
  rw [← intervalIntegral.integral_of_le zero_le_one]
  exact product_interpolation _ hp

end
end Polar

#print axioms Polar.curvature_bound
#print axioms Polar.averaged_heat
