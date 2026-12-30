import Paper.HalfCubeCovarianceLimit
import Paper.TriangularLaw
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Real.Pi.Bounds

open Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Paper

variable {T : ℕ}

private theorem halfCubeKappaSq_div_pi_lt_half (ε : ℝ) (hε : 0 ≤ ε) :
    halfCubeKappa ε ^ 2 / Real.pi < 1 / 2 := by
  have h0 := halfCubeKappa_nonneg hε
  have h1 := halfCubeKappa_lt_one ε
  have hp := Real.pi_gt_three
  apply (div_lt_iff₀ Real.pi_pos).2
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1.le)]

noncomputable def halfCubeBlockPair (V W : Finset (Fin T)) (x : Row T × Row T) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![normalizedBlockPairProjection V W 1 0 x, normalizedBlockPairProjection V W 0 1 x]

theorem halfCubeBlockPair_inner (V W : Finset (Fin T)) (x : Row T × Row T)
    (a : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (halfCubeBlockPair V W x) a = normalizedBlockPairProjection V W (a 0) (a 1) x := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, halfCubeBlockPair, normalizedBlockPairProjection]
  ring

theorem halfCubeBlockPair_swap (V W : Finset (Fin T)) (x : Row T × Row T) :
    halfCubeBlockPair V W (Prod.swap x) = -halfCubeBlockPair V W x := by
  ext i
  fin_cases i <;> simp [halfCubeBlockPair, normalizedBlockPairProjection_swap]

noncomputable def halfCubeLimitCovariance (ε : ℝ) : _root_.Matrix (Fin 2) (Fin 2) ℝ :=
  let τ := halfCubeKappa ε ^ 2 / Real.pi
  !![1 - τ, -τ; -τ, 1 - τ]

private theorem halfCubeLimitCovariance_quadratic (ε : ℝ) (u : Fin 2 → ℝ) :
    u ⬝ᵥ halfCubeLimitCovariance ε *ᵥ u =
      (1 - halfCubeKappa ε ^ 2 / Real.pi) * (u 0 ^ 2 + u 1 ^ 2) -
        2 * (halfCubeKappa ε ^ 2 / Real.pi) * u 0 * u 1 := by
  simp [halfCubeLimitCovariance, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem halfCubeLimitCovariance_posSemidef (ε : ℝ) (hε : 0 ≤ ε) :
    (halfCubeLimitCovariance ε).PosSemidef := by
  rw [_root_.Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [halfCubeLimitCovariance]
  · intro u
    change 0 ≤ u ⬝ᵥ halfCubeLimitCovariance ε *ᵥ u
    rw [halfCubeLimitCovariance_quadratic]
    let τ := halfCubeKappa ε ^ 2 / Real.pi
    have hτ : τ < 1 / 2 := halfCubeKappaSq_div_pi_lt_half ε hε
    change 0 ≤ (1 - τ) * (u 0 ^ 2 + u 1 ^ 2) - 2 * τ * u 0 * u 1
    convert add_nonneg
      (mul_nonneg (show 0 ≤ 1 / 2 - τ by linarith) (sq_nonneg (u 0 + u 1)))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (u 0 - u 1))) using 1
    ring

noncomputable def halfCubeLimitGaussian (ε : ℝ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
  ⟨multivariateGaussian 0 (halfCubeLimitCovariance ε), inferInstance⟩

theorem halfCubeLimitGaussian_charFun (ε : ℝ) (hε : 0 ≤ ε)
    (u : EuclideanSpace ℝ (Fin 2)) :
    charFun (halfCubeLimitGaussian ε : Measure (EuclideanSpace ℝ (Fin 2))) u =
      ((Real.exp (-((1 - halfCubeKappa ε ^ 2 / Real.pi) * (u 0 ^ 2 + u 1 ^ 2) -
        2 * (halfCubeKappa ε ^ 2 / Real.pi) * u 0 * u 1) / 2) : ℝ) : ℂ) := by
  change charFun (multivariateGaussian 0 (halfCubeLimitCovariance ε)) u = _
  rw [charFun_multivariateGaussian (halfCubeLimitCovariance_posSemidef ε hε), inner_zero_right,
    halfCubeLimitCovariance_quadratic]
  push_cast
  simp only [zero_mul, zero_sub, neg_div]

/-- The paired signed-row half-cube experiment converges to the two-block Gaussian law. -/
theorem tendsto_halfCubeBlockPairProbability {D m : ℕ → ℕ}
    (hD : Tendsto D atTop atTop) (hm : Tendsto m atTop atTop)
    (hOdd : ∀ j, Odd (D j)) (t : ∀ j, Fin (D j)) {ε : ℝ} (hε : 0 ≤ ε)
    (V W : ∀ j, Finset (Fin (D j))) (hVW : ∀ j, Disjoint (V j) (W j))
    (hV : ∀ j, 0 < (V j).card) (hW : ∀ j, 0 < (W j).card)
    (hVlimit : Tendsto (fun j => ((V j).card : ℝ) / (D j : ℝ)) atTop (𝓝 (1 / 2)))
    (hWlimit : Tendsto (fun j => ((W j).card : ℝ) / (D j : ℝ)) atTop (𝓝 (1 / 2))) :
    Tendsto (fun j => finiteProductProbability (m j) (halfCubePairWeight hε (hOdd j))
      (halfCubeBlockPair (V j) (W j)) (halfCubePairWeight_nonneg hε (hOdd j))
      (halfCubePairWeight_sum hε (hOdd j))) atTop (𝓝 (halfCubeLimitGaussian ε)) := by
  refine tendsto_finiteProductProbability_of_variance hm _ _ _ _
    (fun j => Equiv.prodComm (Row (D j)) (Row (D j))) ?_ ?_ _
    (fun u => (1 - halfCubeKappa ε ^ 2 / Real.pi) * (u 0 ^ 2 + u 1 ^ 2) -
      2 * (halfCubeKappa ε ^ 2 / Real.pi) * u 0 * u 1)
    (halfCubeLimitGaussian_charFun ε hε) ?_ ?_
  · exact fun j x => halfCubePairWeight_swap hε (hOdd j) x
  · exact fun j x => halfCubeBlockPair_swap (V j) (W j) x
  · intro u
    simpa only [halfCubeBlockPair_inner] using
      tendsto_halfCubePair_projection_second hD hOdd t hε V W hVW hV hW hVlimit hWlimit (u 0) (u 1)
  · intro u
    refine ⟨3072 * Real.exp (1 / 2) * (u 0 ^ 4 + u 1 ^ 4), fun j => ?_⟩
    simp only [halfCubeBlockPair_inner]
    exact halfCubePair_projection_fourth hε (hOdd j) (hV j) (hW j) (u 0) (u 1)

end Paper
