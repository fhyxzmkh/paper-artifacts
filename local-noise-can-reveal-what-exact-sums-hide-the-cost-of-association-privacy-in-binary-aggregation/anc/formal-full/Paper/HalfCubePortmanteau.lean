import Paper.HalfCubeWeak
import Mathlib.MeasureTheory.Measure.Portmanteau

open Set Filter Topology MeasureTheory ProbabilityTheory

set_option autoImplicit false

namespace Paper

def halfCubeQuadrantEvent (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | c * (u 0 * u 1) < 0}

theorem halfCubeLimitGaussian_axis_null (ε : ℝ) (hε : 0 ≤ ε) (i : Fin 2) :
    (halfCubeLimitGaussian ε : Measure (EuclideanSpace ℝ (Fin 2))) {u | u i = 0} = 0 := by
  change multivariateGaussian 0 (halfCubeLimitCovariance ε) {u | u i = 0} = 0
  have hP := measurePreserving_eval_multivariateGaussian (μ := 0)
    (halfCubeLimitCovariance_posSemidef ε hε) (i := i)
  have hdiag : halfCubeLimitCovariance ε i i = 1 - halfCubeKappa ε ^ 2 / Real.pi := by
    fin_cases i <;> simp [halfCubeLimitCovariance]
  have hpos : 0 < halfCubeLimitCovariance ε i i := by
    have hκ0 := halfCubeKappa_nonneg hε
    have hκ1 := halfCubeKappa_lt_one ε
    have hκ2 : halfCubeKappa ε ^ 2 < Real.pi := by
      nlinarith [Real.pi_gt_three, mul_nonneg hκ0 (sub_nonneg.mpr hκ1.le)]
    rw [hdiag]
    exact sub_pos.mpr ((div_lt_iff₀ Real.pi_pos).2 (by simpa using hκ2))
  have hv : (halfCubeLimitCovariance ε i i).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.2 hpos).ne'
  let := nullSingletonClass_gaussianReal (μ := (0 : EuclideanSpace ℝ (Fin 2)) i) hv
  change multivariateGaussian 0 (halfCubeLimitCovariance ε) ((fun u : EuclideanSpace ℝ (Fin 2) =>
    u i) ⁻¹' {(0 : ℝ)}) = 0
  rw [← Measure.map_apply hP.measurable (measurableSet_singleton _), hP.map_eq, measure_singleton]

theorem halfCubeLimitGaussian_quadrant_frontier_null (ε : ℝ) (hε : 0 ≤ ε)
    {c : ℝ} (hc : c ≠ 0) :
    (halfCubeLimitGaussian ε : Measure (EuclideanSpace ℝ (Fin 2)))
      (frontier (halfCubeQuadrantEvent c)) = 0 := by
  have hsub : frontier (halfCubeQuadrantEvent c) ⊆ {u | u 0 = 0} ∪ {u | u 1 = 0} := by
    have hf : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => c * (u 0 * u 1)) := by fun_prop
    intro u hu
    have he : c * (u 0 * u 1) = 0 := frontier_lt_subset_eq hf continuous_const hu
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hc))
  exact measure_mono_null hsub (measure_union_null
    (halfCubeLimitGaussian_axis_null ε hε 0) (halfCubeLimitGaussian_axis_null ε hε 1))

/-- Open quadrant probabilities also converge for any weak limit with this Gaussian covariance. -/
theorem tendsto_halfCubeQuadrantEvent {ε : ℝ} (hε : 0 ≤ ε) {c : ℝ} (hc : c ≠ 0)
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))}
    (hμ : Tendsto μ atTop (𝓝 (halfCubeLimitGaussian ε))) :
    Tendsto (fun j => (μ j : Measure (EuclideanSpace ℝ (Fin 2))) (halfCubeQuadrantEvent c))
      atTop (𝓝 ((halfCubeLimitGaussian ε : Measure (EuclideanSpace ℝ (Fin 2)))
        (halfCubeQuadrantEvent c))) := by
  exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ
    (halfCubeLimitGaussian_quadrant_frontier_null ε hε hc)

end Paper
