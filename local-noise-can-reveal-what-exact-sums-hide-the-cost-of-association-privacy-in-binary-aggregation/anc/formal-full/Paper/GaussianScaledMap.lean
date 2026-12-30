import Paper.GaussianSector
import Paper.HalfCubePortmanteau

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace Paper

noncomputable def scaledNegCorrGaussianMap (σ τ r : ℝ) (z : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![σ * z.1, τ * negativeCorrelatedCoordinate r z]

theorem measurable_scaledNegCorrGaussianMap (σ τ r : ℝ) :
    Measurable (scaledNegCorrGaussianMap σ τ r) := by
  unfold scaledNegCorrGaussianMap negativeCorrelatedCoordinate
  fun_prop

theorem charFun_scaledNegCorrGaussianMap (σ τ r : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    charFun (independentStandardGaussians.map (scaledNegCorrGaussianMap σ τ r)) u =
      let a := σ * u 0 - τ * r * u 1
      let b := τ * Real.sqrt (1 - r ^ 2) * u 1
      Complex.exp (-(a ^ 2 + b ^ 2 : ℝ) / 2) := by
  let a := σ * u 0 - τ * r * u 1
  let b := τ * Real.sqrt (1 - r ^ 2) * u 1
  change charFun (independentStandardGaussians.map (scaledNegCorrGaussianMap σ τ r)) u =
    Complex.exp (-(a ^ 2 + b ^ 2 : ℝ) / 2)
  have hinner (z : ℝ × ℝ) : inner ℝ (scaledNegCorrGaussianMap σ τ r z) u = a * z.1 + b * z.2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, scaledNegCorrGaussianMap, negativeCorrelatedCoordinate, a, b]
    ring
  rw [charFun_apply, integral_map (measurable_scaledNegCorrGaussianMap σ τ r).aemeasurable (by fun_prop)]
  simp only [hinner, Complex.ofReal_add, Complex.ofReal_mul, add_mul, Complex.exp_add]
  unfold independentStandardGaussians
  rw [integral_prod_mul (fun x : ℝ => Complex.exp ((a : ℂ) * (x : ℂ) * Complex.I))
    (fun x : ℝ => Complex.exp ((b : ℂ) * (x : ℂ) * Complex.I))]
  change (∫ x, Complex.exp ((a : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 1) *
    (∫ x, Complex.exp ((b : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 1) = _
  have hc (c : ℝ) :
      (∫ x, Complex.exp ((c : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 1) =
        charFun (gaussianReal 0 1) c := by
    rw [charFun_apply]
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
  have hG (c : ℝ) : charFun (gaussianReal 0 1) c = Complex.exp (-((c : ℂ) ^ 2) / 2) := by
    rw [charFun_gaussianReal]
    simp [neg_div]
  rw [hc, hc, hG, hG, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem map_scaledNegCorrGaussian_oppositeSign {σ τ r : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ((independentStandardGaussians.map (scaledNegCorrGaussianMap σ τ r))
      (halfCubeQuadrantEvent 1)).toReal = 1 / 2 + Real.arcsin r / Real.pi := by
  have hA : MeasurableSet (halfCubeQuadrantEvent 1) := by
    unfold halfCubeQuadrantEvent
    exact measurableSet_lt (show Measurable (fun u : EuclideanSpace ℝ (Fin 2) =>
      (1 : ℝ) * (u 0 * u 1)) by fun_prop) measurable_const
  rw [Measure.map_apply (measurable_scaledNegCorrGaussianMap σ τ r) hA]
  have hpre : scaledNegCorrGaussianMap σ τ r ⁻¹' halfCubeQuadrantEvent 1 =
      {z : ℝ × ℝ | z.1 * negativeCorrelatedCoordinate r z < 0} := by
    ext z
    change (1 * (σ * z.1 * (τ * negativeCorrelatedCoordinate r z)) < 0) ↔
      z.1 * negativeCorrelatedCoordinate r z < 0
    rw [show 1 * (σ * z.1 * (τ * negativeCorrelatedCoordinate r z)) =
        (σ * τ) * (z.1 * negativeCorrelatedCoordinate r z) by ring]
    simpa only [mul_zero] using (mul_lt_mul_iff_of_pos_left (mul_pos hσ hτ) :
      (σ * τ) * (z.1 * negativeCorrelatedCoordinate r z) < (σ * τ) * 0 ↔ _)
  rw [hpre, independentStandardGaussians_oppositeSign hr0 hr1, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]
  have ha : 0 ≤ Real.arcsin r := Real.arcsin_nonneg.2 hr0
  rw [ENNReal.toReal_ofReal (by positivity)]
  norm_num
  field_simp

end Paper
