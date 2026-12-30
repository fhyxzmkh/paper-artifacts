import Paper.GaussianScaledMap
import Paper.HalfCubeFixedCorrelation

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace Paper

variable {T : ℕ}

private theorem halfCubeFixedVariances_pos {ε : ℝ} (hε : 0 < ε) (hT : Odd T) (t : Fin T)
    (V : Finset (Fin T)) :
    0 < 1 - (V.card : ℝ) * (halfCubeMask hε.le hT).gain t ^ 2 := by
  have hVN : V.card ≤ T := by simpa only [Fintype.card_fin] using Finset.card_le_univ V
  have hC : (V.card : ℝ) ≤ (T : ℝ) := by exact_mod_cast hVN
  have hL := mul_le_mul_of_nonneg_right hC (sq_nonneg ((halfCubeMask hε.le hT).gain t))
  exact sub_pos.2 (hL.trans_lt (halfCubeMask_scaledGain_sq_lt_one hε hT t))

theorem halfCubeFixedGaussian_eq_map {ε : ℝ} (hε : 0 < ε) (hT : Odd T) (t : Fin T)
    {V W : Finset (Fin T)} (hVW : Disjoint V W) (hV : 0 < V.card) (hW : 0 < W.card) :
    let g := (halfCubeMask hε.le hT).gain t
    (halfCubeFixedGaussian hε.le hT t V W : Measure (EuclideanSpace ℝ (Fin 2))) =
      independentStandardGaussians.map
        (scaledNegCorrGaussianMap (Real.sqrt (1 - (V.card : ℝ) * g ^ 2))
          (Real.sqrt (1 - (W.card : ℝ) * g ^ 2)) (halfCubeFixedCorrelation hε.le hT t V W)) := by
  let g := (halfCubeMask hε.le hT).gain t
  let v := 1 - (V.card : ℝ) * g ^ 2
  let w := 1 - (W.card : ℝ) * g ^ 2
  let k := Real.sqrt (V.card : ℝ) * Real.sqrt (W.card : ℝ) * g ^ 2
  let σ := Real.sqrt v
  let τ := Real.sqrt w
  let r := halfCubeFixedCorrelation hε.le hT t V W
  let s := Real.sqrt (1 - r ^ 2)
  have hv : 0 < v := halfCubeFixedVariances_pos hε hT t V
  have hw : 0 < w := halfCubeFixedVariances_pos hε hT t W
  have hσ : σ ^ 2 = v := Real.sq_sqrt hv.le
  have hτ : τ ^ 2 = w := Real.sq_sqrt hw.le
  obtain ⟨hr0, hr1⟩ := halfCubeFixedCorrelation_bounds hε hT t hVW hV hW
  have hs : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by
    have h0 : 0 ≤ r := hr0.le
    have h1 : r < 1 := hr1
    nlinarith only [h0, h1, mul_nonneg h0 (sub_nonneg.mpr h1.le)])
  have hK : r * (σ * τ) = k := by
    change k / (σ * τ) * (σ * τ) = k
    exact div_mul_cancel₀ _ (mul_ne_zero (Real.sqrt_pos.2 hv).ne' (Real.sqrt_pos.2 hw).ne')
  change multivariateGaussian 0 (halfCubeFixedCovariance hε.le hT t V W) =
    independentStandardGaussians.map (scaledNegCorrGaussianMap σ τ r)
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_multivariateGaussian (halfCubeFixedCovariance_posSemidef hε.le hT t hVW hV hW),
    charFun_scaledNegCorrGaussianMap, inner_zero_right]
  let a := σ * u 0 - τ * r * u 1
  let b := τ * s * u 1
  have hQ : u ⬝ᵥ halfCubeFixedCovariance hε.le hT t V W *ᵥ u =
      v * (u 0)^2 + w * (u 1)^2 - 2 * k * u 0 * u 1 := by
    simp [halfCubeFixedCovariance, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two, v, w, k, g]
    ring
  have hR : a ^ 2 + b ^ 2 = v * (u 0)^2 + w * (u 1)^2 - 2 * k * u 0 * u 1 := by
    have hR₀ : a ^ 2 + b ^ 2 =
        σ ^ 2 * u 0 ^ 2 + τ ^ 2 * u 1 ^ 2 - 2 * (r * (σ * τ)) * u 0 * u 1 := by
      unfold a b
      linear_combination (τ * u 1)^2 * hs
    rw [hR₀, hσ, hτ, hK]
  change Complex.exp ((0 : ℂ) * Complex.I -
      (↑(u ⬝ᵥ halfCubeFixedCovariance hε.le hT t V W *ᵥ u) : ℂ) / 2) =
    Complex.exp (-(a ^ 2 + b ^ 2 : ℝ) / 2)
  rw [hQ, hR, zero_mul, zero_sub, neg_div]

theorem halfCubeFixedGaussian_oppositeSign {ε : ℝ} (hε : 0 < ε) (hT : Odd T)
    (t : Fin T) {V W : Finset (Fin T)} (hVW : Disjoint V W) (hV : 0 < V.card) (hW : 0 < W.card) :
    ((halfCubeFixedGaussian hε.le hT t V W : Measure (EuclideanSpace ℝ (Fin 2)))
      (halfCubeQuadrantEvent 1)).toReal =
      1 / 2 + Real.arcsin (halfCubeFixedCorrelation hε.le hT t V W) / Real.pi := by
  rw [halfCubeFixedGaussian_eq_map hε hT t hVW hV hW]
  obtain ⟨hr0, hr1⟩ := halfCubeFixedCorrelation_bounds hε hT t hVW hV hW
  exact map_scaledNegCorrGaussian_oppositeSign
    (Real.sqrt_pos.2 (halfCubeFixedVariances_pos hε hT t V))
    (Real.sqrt_pos.2 (halfCubeFixedVariances_pos hε hT t W)) hr0.le hr1.le

private theorem fixedQuadrantEvent_measurable (c : ℝ) :
    MeasurableSet (halfCubeQuadrantEvent c) := by
  unfold halfCubeQuadrantEvent
  exact measurableSet_lt (show Measurable (fun u : EuclideanSpace ℝ (Fin 2) =>
    c * (u 0 * u 1)) by fun_prop) measurable_const

theorem quadrantDifference_of_oppositeSign
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
    (hAxis : ∀ i : Fin 2, (ν : Measure (EuclideanSpace ℝ (Fin 2))) {u | u i = 0} = 0)
    (hNeg : ((ν : Measure (EuclideanSpace ℝ (Fin 2))) (halfCubeQuadrantEvent 1)).toReal =
      1 / 2 + Real.arcsin r / Real.pi) :
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := ν
    (μ (halfCubeQuadrantEvent 1)).toReal - (μ (halfCubeQuadrantEvent (-1))).toReal =
      2 / Real.pi * Real.arcsin r := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := ν
  let A := halfCubeQuadrantEvent 1
  let B := halfCubeQuadrantEvent (-1)
  let N : Set (EuclideanSpace ℝ (Fin 2)) := {u | u 0 * u 1 = 0}
  have hA : MeasurableSet A := fixedQuadrantEvent_measurable 1
  have hB : MeasurableSet B := fixedQuadrantEvent_measurable (-1)
  have hN : MeasurableSet N := by
    unfold N
    exact measurableSet_eq_fun
      (show Measurable (fun u : EuclideanSpace ℝ (Fin 2) => u 0 * u 1) by fun_prop) measurable_const
  have hnull : μ N = 0 := by
    exact measure_mono_null (fun u hu => mul_eq_zero.mp hu) (measure_union_null
      (hAxis 0) (hAxis 1))
  have hd : Disjoint A B := by
    refine Set.disjoint_left.2 fun u huA huB => ?_
    change 1 * (u 0 * u 1) < 0 at huA
    change -1 * (u 0 * u 1) < 0 at huB
    linarith
  have hc : A ∪ B = Nᶜ := by
    ext u
    change (1 * (u 0 * u 1) < 0 ∨ -1 * (u 0 * u 1) < 0) ↔ u 0 * u 1 ≠ 0
    constructor
    · rintro (h | h) he <;> rw [he, mul_zero] at h <;> exact lt_irrefl _ h
    · intro h
      rcases lt_or_gt_of_ne h with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  have hsum : μ A + μ B = 1 := by
    rw [← measure_union hd hB, hc, measure_compl hN (measure_ne_top μ N), hnull, tsub_zero,
      measure_univ]
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ B), ENNReal.toReal_one] at hreal
  change (μ A).toReal - (μ B).toReal = _
  have hfirst : (μ A).toReal = _ := hNeg
  calc
    _ = 2 * (μ A).toReal - 1 := by linarith only [hreal]
    _ = _ := by rw [hfirst]; ring

theorem halfCubeFixedGaussian_axis_null {ε : ℝ} (hε : 0 < ε) (hT : Odd T)
    (t : Fin T) {V W : Finset (Fin T)} (hVW : Disjoint V W) (hV : 0 < V.card) (hW : 0 < W.card)
    (i : Fin 2) :
    (halfCubeFixedGaussian hε.le hT t V W : Measure (EuclideanSpace ℝ (Fin 2)))
      {u | u i = 0} = 0 := by
  change multivariateGaussian 0 (halfCubeFixedCovariance hε.le hT t V W) {u | u i = 0} = 0
  have hP := measurePreserving_eval_multivariateGaussian (μ := 0)
    (halfCubeFixedCovariance_posSemidef hε.le hT t hVW hV hW) (i := i)
  have hv : 0 < halfCubeFixedCovariance hε.le hT t V W i i := by
    fin_cases i
    · simpa [halfCubeFixedCovariance] using halfCubeFixedVariances_pos hε hT t V
    · simpa [halfCubeFixedCovariance] using halfCubeFixedVariances_pos hε hT t W
  have hv' : (halfCubeFixedCovariance hε.le hT t V W i i).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.2 hv).ne'
  let := nullSingletonClass_gaussianReal (μ := (0 : EuclideanSpace ℝ (Fin 2)) i) hv'
  change multivariateGaussian 0 (halfCubeFixedCovariance hε.le hT t V W)
    ((fun u : EuclideanSpace ℝ (Fin 2) => u i) ⁻¹' {(0 : ℝ)}) = 0
  rw [← Measure.map_apply hP.measurable (measurableSet_singleton _), hP.map_eq, measure_singleton]

theorem halfCubeFixedGaussian_arcsin_difference {ε : ℝ} (hε : 0 < ε) (hT : Odd T)
    (t : Fin T) {V W : Finset (Fin T)} (hVW : Disjoint V W) (hV : 0 < V.card) (hW : 0 < W.card) :
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := halfCubeFixedGaussian hε.le hT t V W
    (μ (halfCubeQuadrantEvent 1)).toReal - (μ (halfCubeQuadrantEvent (-1))).toReal =
      2 / Real.pi * Real.arcsin (halfCubeFixedCorrelation hε.le hT t V W) :=
  quadrantDifference_of_oppositeSign _ _
    (halfCubeFixedGaussian_axis_null hε hT t hVW hV hW)
    (halfCubeFixedGaussian_oppositeSign hε hT t hVW hV hW)

theorem tendsto_halfCubeFixedQuadrantEvent {ε : ℝ} (hε : 0 < ε) (hT : Odd T) (t : Fin T)
    {V W : Finset (Fin T)} (hVW : Disjoint V W) (hV : 0 < V.card) (hW : 0 < W.card)
    {c : ℝ} (hc : c ≠ 0) {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))}
    (hμ : Tendsto μ atTop (𝓝 (halfCubeFixedGaussian hε.le hT t V W))) :
    Tendsto (fun j => (μ j : Measure (EuclideanSpace ℝ (Fin 2))) (halfCubeQuadrantEvent c))
      atTop (𝓝 ((halfCubeFixedGaussian hε.le hT t V W : Measure (EuclideanSpace ℝ (Fin 2)))
        (halfCubeQuadrantEvent c))) := by
  refine ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ ?_
  have hsub : frontier (halfCubeQuadrantEvent c) ⊆ {u | u 0 = 0} ∪ {u | u 1 = 0} := by
    have hf : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => c * (u 0 * u 1)) := by fun_prop
    intro u hu
    have he : c * (u 0 * u 1) = 0 := frontier_lt_subset_eq hf continuous_const hu
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hc))
  exact measure_mono_null hsub (measure_union_null
    (halfCubeFixedGaussian_axis_null hε hT t hVW hV hW 0)
    (halfCubeFixedGaussian_axis_null hε hT t hVW hV hW 1))

end Paper
