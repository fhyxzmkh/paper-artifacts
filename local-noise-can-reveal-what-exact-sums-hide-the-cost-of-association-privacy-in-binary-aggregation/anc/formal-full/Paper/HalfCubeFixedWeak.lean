import Paper.HalfCubeWeak

open Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

noncomputable def halfCubeFixedCovariance {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    (t : Fin T) (V W : Finset (Fin T)) : _root_.Matrix (Fin 2) (Fin 2) ℝ :=
  let g := (halfCubeMask hε hT).gain t
  let v := 1 - (V.card : ℝ) * g ^ 2
  let w := 1 - (W.card : ℝ) * g ^ 2
  let c := -(Real.sqrt (V.card : ℝ) * Real.sqrt (W.card : ℝ) * g ^ 2)
  !![v, c; c, w]

private theorem halfCubeFixedCovariance_quadratic {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    (t : Fin T) {V W : Finset (Fin T)} (hVW : Disjoint V W) (hV : 0 < V.card) (hW : 0 < W.card)
    (u : Fin 2 → ℝ) :
    u ⬝ᵥ halfCubeFixedCovariance hε hT t V W *ᵥ u =
      ∑ x, halfCubePairWeight hε hT x * normalizedBlockPairProjection V W (u 0) (u 1) x ^ 2 := by
  rw [halfCubePair_projection_second hε hT t hVW hV hW]
  simp [halfCubeFixedCovariance, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem halfCubeFixedCovariance_posSemidef {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    (t : Fin T) {V W : Finset (Fin T)} (hVW : Disjoint V W) (hV : 0 < V.card) (hW : 0 < W.card) :
    (halfCubeFixedCovariance hε hT t V W).PosSemidef := by
  rw [_root_.Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [halfCubeFixedCovariance]
  · intro u
    change 0 ≤ u ⬝ᵥ halfCubeFixedCovariance hε hT t V W *ᵥ u
    rw [halfCubeFixedCovariance_quadratic hε hT t hVW hV hW]
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (halfCubePairWeight_nonneg hε hT x) (sq_nonneg _)

noncomputable def halfCubeFixedGaussian {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    (t : Fin T) (V W : Finset (Fin T)) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
  ⟨multivariateGaussian 0 (halfCubeFixedCovariance hε hT t V W), inferInstance⟩

/-- At fixed odd dimension the balanced half-cube experiment has its exact two-block Gaussian limit. -/
theorem tendsto_halfCubeFixedBlockPairProbability {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    (t : Fin T) {V W : Finset (Fin T)} (hVW : Disjoint V W) (hV : 0 < V.card) (hW : 0 < W.card) :
    Tendsto (fun j => finiteProductProbability (m j) (halfCubePairWeight hε hT)
      (halfCubeBlockPair V W) (halfCubePairWeight_nonneg hε hT) (halfCubePairWeight_sum hε hT))
      atTop (𝓝 (halfCubeFixedGaussian hε hT t V W)) := by
  refine tendsto_finiteProductProbability_of_variance hm _ _ _ _
    (fun _ => Equiv.prodComm (Row T) (Row T))
    (fun _ x => halfCubePairWeight_swap hε hT x) (fun _ x => halfCubeBlockPair_swap V W x) _
    (fun u => ∑ x, halfCubePairWeight hε hT x * normalizedBlockPairProjection V W (u 0) (u 1) x ^ 2)
    ?_ ?_ ?_
  · intro u
    change charFun (multivariateGaussian 0 (halfCubeFixedCovariance hε hT t V W)) u = _
    rw [charFun_multivariateGaussian (halfCubeFixedCovariance_posSemidef hε hT t hVW hV hW),
      inner_zero_right, halfCubeFixedCovariance_quadratic hε hT t hVW hV hW]
    push_cast
    simp only [zero_mul, zero_sub, neg_div]
  · intro u
    simpa only [halfCubeBlockPair_inner] using tendsto_const_nhds (x :=
      ∑ x, halfCubePairWeight hε hT x * normalizedBlockPairProjection V W (u 0) (u 1) x ^ 2)
  · intro u
    refine ⟨3072 * Real.exp (1 / 2) * (u 0 ^ 4 + u 1 ^ 4), fun _ => ?_⟩
    simp only [halfCubeBlockPair_inner]
    exact halfCubePair_projection_fourth hε hT hV hW (u 0) (u 1)

end Paper
