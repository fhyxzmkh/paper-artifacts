import Paper.GaussianAngle
import Paper.GaussianPolar

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false

namespace Paper

noncomputable def independentStandardGaussians : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

instance : IsProbabilityMeasure independentStandardGaussians := by
  unfold independentStandardGaussians
  infer_instance

private noncomputable def gaussianRadialDensity (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ 2 * Real.exp (-s / 2))

theorem independentStandardGaussians_radial :
    independentStandardGaussians =
      volume.withDensity (fun z : ℝ × ℝ => gaussianRadialDensity (z.1 ^ 2 + z.2 ^ 2)) := by
  unfold independentStandardGaussians
  rw [gaussianReal_of_var_ne_zero _ (by norm_num),
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  congr 1
  funext z
  simp only [gaussianPDF, gaussianRadialDensity]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [show (-(z.1 ^ 2 + z.2 ^ 2) / 2) = -z.1 ^ 2 / 2 + -z.2 ^ 2 / 2 by ring, Real.exp_add]
  ring

noncomputable def negativeCorrelatedCoordinate (r : ℝ) (z : ℝ × ℝ) : ℝ :=
  -r * z.1 + Real.sqrt (1 - r ^ 2) * z.2

def standardGaussianRightLower (r : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ negativeCorrelatedCoordinate r z < 0}

theorem independentStandardGaussians_rightLower {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    independentStandardGaussians (standardGaussianRightLower r) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ * ENNReal.ofReal (Real.pi / 2 + Real.arcsin r) := by
  rw [independentStandardGaussians_radial]
  let B := {θ ∈ Ioo (-Real.pi) Real.pi | 0 < Real.cos θ ∧
      -r * Real.cos θ + Real.sqrt (1 - r ^ 2) * Real.sin θ < 0}
  have hB : B = Ioo (-(Real.pi / 2)) (Real.arcsin r) := rightLowerGaussianAngle_set hr0 hr1
  have hg : Measurable gaussianRadialDensity := by unfold gaussianRadialDensity; fun_prop
  have hProb : IsProbabilityMeasure
    (volume.withDensity (fun z : ℝ × ℝ => gaussianRadialDensity (z.1 ^ 2 + z.2 ^ 2))) := by
    rw [← independentStandardGaussians_radial]
    infer_instance
  have hA : MeasurableSet (standardGaussianRightLower r) := by
    unfold standardGaussianRightLower negativeCorrelatedCoordinate
    have hzero : Measurable (fun _ : ℝ × ℝ => (0 : ℝ)) := measurable_const
    exact (measurableSet_lt hzero measurable_fst).inter
      (measurableSet_lt (show Measurable (fun z : ℝ × ℝ =>
        -r * z.1 + Real.sqrt (1 - r ^ 2) * z.2) by fun_prop) hzero)
  rw [radialProbability_sector gaussianRadialDensity hg hProb _ hA B
    (by rw [hB]; exact measurableSet_Ioo) (fun _ h => h.1) ?_, rightLowerGaussianAngle_volume hr0 hr1]
  intro p hp
  change (0 < p.1 * Real.cos p.2 ∧
    -r * (p.1 * Real.cos p.2) + Real.sqrt (1 - r ^ 2) * (p.1 * Real.sin p.2) < 0) ↔ p.2 ∈ B
  have hRad : 0 < p.1 := hp.1
  have hn (v : ℝ) : p.1 * v < 0 ↔ v < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_of_pos_left hRad :
      p.1 * v < p.1 * 0 ↔ v < 0)
  rw [show -r * (p.1 * Real.cos p.2) + Real.sqrt (1 - r ^ 2) * (p.1 * Real.sin p.2) =
    p.1 * (-r * Real.cos p.2 + Real.sqrt (1 - r ^ 2) * Real.sin p.2) by ring,
    mul_pos_iff_of_pos_left hRad, hn]
  exact ⟨fun h => ⟨hp.2, h⟩, And.right⟩

private theorem measurable_negativeCorrelatedCoordinate (r : ℝ) :
    Measurable (negativeCorrelatedCoordinate r) := by
  unfold negativeCorrelatedCoordinate
  fun_prop

private theorem standardGaussianRightLower_measurable (r : ℝ) :
    MeasurableSet (standardGaussianRightLower r) :=
  let hzero : Measurable (fun _ : ℝ × ℝ => (0 : ℝ)) := measurable_const
  (measurableSet_lt hzero measurable_fst).inter
    (measurableSet_lt (measurable_negativeCorrelatedCoordinate r) hzero)

private def standardGaussianLeftUpper (r : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 < 0 ∧ 0 < negativeCorrelatedCoordinate r z}

private theorem standardGaussianLeftUpper_measurable (r : ℝ) :
    MeasurableSet (standardGaussianLeftUpper r) :=
  let hzero : Measurable (fun _ : ℝ × ℝ => (0 : ℝ)) := measurable_const
  (measurableSet_lt measurable_fst hzero).inter
    (measurableSet_lt hzero (measurable_negativeCorrelatedCoordinate r))

private theorem independentStandardGaussians_neg :
    independentStandardGaussians.map (fun z : ℝ × ℝ => (-z.1, -z.2)) =
      independentStandardGaussians := by
  unfold independentStandardGaussians
  change ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (Prod.map (fun x : ℝ => -x) (fun x : ℝ => -x)) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  simp only [gaussianReal_map_neg, neg_zero]

private theorem independentStandardGaussians_leftUpper (r : ℝ) :
    independentStandardGaussians (standardGaussianLeftUpper r) =
      independentStandardGaussians (standardGaussianRightLower r) := by
  conv_rhs => rw [← independentStandardGaussians_neg]
  rw [Measure.map_apply (by fun_prop) (standardGaussianRightLower_measurable r)]
  congr 1
  ext z
  have h : negativeCorrelatedCoordinate r (-z.1, -z.2) = -negativeCorrelatedCoordinate r z := by
    unfold negativeCorrelatedCoordinate
    ring
  change (z.1 < 0 ∧ 0 < negativeCorrelatedCoordinate r z) ↔
    (0 < -z.1 ∧ negativeCorrelatedCoordinate r (-z.1, -z.2) < 0)
  simp [h]

/-- Exact opposite-sign probability for a standardized bivariate normal with correlation -r. -/
theorem independentStandardGaussians_oppositeSign {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    independentStandardGaussians {z | z.1 * negativeCorrelatedCoordinate r z < 0} =
      2 * ((ENNReal.ofReal (2 * Real.pi))⁻¹ * ENNReal.ofReal (Real.pi / 2 + Real.arcsin r)) := by
  have he : {z : ℝ × ℝ | z.1 * negativeCorrelatedCoordinate r z < 0} =
      standardGaussianRightLower r ∪ standardGaussianLeftUpper r := by
    ext z
    change z.1 * negativeCorrelatedCoordinate r z < 0 ↔
      (0 < z.1 ∧ negativeCorrelatedCoordinate r z < 0) ∨
        (z.1 < 0 ∧ 0 < negativeCorrelatedCoordinate r z)
    exact mul_neg_iff
  have hd : Disjoint (standardGaussianRightLower r) (standardGaussianLeftUpper r) := by
    refine Set.disjoint_left.2 fun z hz hw => ?_
    exact (not_lt_of_ge hz.1.le) hw.1
  rw [he, measure_union hd (standardGaussianLeftUpper_measurable r),
    independentStandardGaussians_leftUpper, independentStandardGaussians_rightLower hr0 hr1]
  exact (two_mul _).symm

end Paper
