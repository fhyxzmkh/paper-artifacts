import Paper.GaussianSector
import Paper.HalfCubePortmanteau

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Paper

noncomputable def halfCubeLimitCorrelation (ε : ℝ) : ℝ :=
  (halfCubeKappa ε ^ 2 / Real.pi) / (1 - halfCubeKappa ε ^ 2 / Real.pi)

private theorem halfCubeLimitVariance_pos (ε : ℝ) (hε : 0 ≤ ε) :
    0 < 1 - halfCubeKappa ε ^ 2 / Real.pi := by
  have h0 := halfCubeKappa_nonneg hε
  have h1 := halfCubeKappa_lt_one ε
  have hτ : halfCubeKappa ε ^ 2 / Real.pi < 1 / 2 := by
    apply (div_lt_iff₀ Real.pi_pos).2
    nlinarith [Real.pi_gt_three, mul_nonneg h0 (sub_nonneg.mpr h1.le)]
  linarith

theorem halfCubeLimitCorrelation_mem (ε : ℝ) (hε : 0 ≤ ε) :
    halfCubeLimitCorrelation ε ∈ Ico 0 1 := by
  have h0 := halfCubeKappa_nonneg hε
  have h1 := halfCubeKappa_lt_one ε
  have hτ : halfCubeKappa ε ^ 2 / Real.pi < 1 / 2 := by
    apply (div_lt_iff₀ Real.pi_pos).2
    nlinarith [Real.pi_gt_three, mul_nonneg h0 (sub_nonneg.mpr h1.le)]
  refine ⟨div_nonneg (by positivity) (halfCubeLimitVariance_pos ε hε).le, ?_⟩
  unfold halfCubeLimitCorrelation
  exact (div_lt_one (halfCubeLimitVariance_pos ε hε)).2 (by linarith)

private noncomputable def halfCubeGaussianMap (ε : ℝ) (z : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let σ := Real.sqrt (1 - halfCubeKappa ε ^ 2 / Real.pi)
  WithLp.toLp 2 ![σ * z.1, σ * negativeCorrelatedCoordinate (halfCubeLimitCorrelation ε) z]

private theorem measurable_halfCubeGaussianMap (ε : ℝ) : Measurable (halfCubeGaussianMap ε) := by
  unfold halfCubeGaussianMap negativeCorrelatedCoordinate
  fun_prop

private theorem charFun_stdProd_Map (ε : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    charFun (independentStandardGaussians.map (halfCubeGaussianMap ε)) u =
      let σ := Real.sqrt (1 - halfCubeKappa ε ^ 2 / Real.pi)
      let r := halfCubeLimitCorrelation ε
      let a := σ * (u 0 - r * u 1)
      let b := σ * Real.sqrt (1 - r ^ 2) * u 1
      Complex.exp (-(a ^ 2 + b ^ 2 : ℝ) / 2) := by
  let σ := Real.sqrt (1 - halfCubeKappa ε ^ 2 / Real.pi)
  let r := halfCubeLimitCorrelation ε
  let a := σ * (u 0 - r * u 1)
  let b := σ * Real.sqrt (1 - r ^ 2) * u 1
  change charFun (independentStandardGaussians.map (halfCubeGaussianMap ε)) u =
    Complex.exp (-(a ^ 2 + b ^ 2 : ℝ) / 2)
  have hinner (z : ℝ × ℝ) : inner ℝ (halfCubeGaussianMap ε z) u = a * z.1 + b * z.2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, halfCubeGaussianMap, negativeCorrelatedCoordinate, a, b, σ, r]
    ring
  rw [charFun_apply, integral_map (measurable_halfCubeGaussianMap ε).aemeasurable (by fun_prop)]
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

theorem halfCubeLimitGaussian_eq_map (ε : ℝ) (hε : 0 ≤ ε) :
    (halfCubeLimitGaussian ε : Measure (EuclideanSpace ℝ (Fin 2))) =
      independentStandardGaussians.map (halfCubeGaussianMap ε) := by
  apply Measure.ext_of_charFun
  funext u
  rw [halfCubeLimitGaussian_charFun ε hε, charFun_stdProd_Map, Complex.ofReal_exp]
  let τ := halfCubeKappa ε ^ 2 / Real.pi
  let r := halfCubeLimitCorrelation ε
  let σ := Real.sqrt (1 - τ)
  let s := Real.sqrt (1 - r ^ 2)
  have hτ : 0 < 1 - τ := halfCubeLimitVariance_pos ε hε
  have hσ : σ ^ 2 = 1 - τ := Real.sq_sqrt hτ.le
  have hr := halfCubeLimitCorrelation_mem ε hε
  have hs : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by
    have h0 : 0 ≤ r := hr.1
    have h1 : r < 1 := hr.2
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1.le)])
  change Complex.exp (((-((1 - τ) * (u 0 ^ 2 + u 1 ^ 2) -
    2 * τ * u 0 * u 1) / 2) : ℝ) : ℂ) =
    Complex.exp (-(((σ * (u 0 - r * u 1)) ^ 2 + (σ * s * u 1) ^ 2 : ℝ) : ℂ) / 2)
  have hq : (σ * (u 0 - r * u 1)) ^ 2 + (σ * s * u 1) ^ 2 =
      (1 - τ) * (u 0 ^ 2 + u 1 ^ 2) - 2 * τ * u 0 * u 1 := by
    simp only [mul_pow, hσ, hs]
    change (1 - τ) * (u 0 - (τ / (1 - τ)) * u 1) ^ 2 +
      ((1 - τ) * (1 - (τ / (1 - τ)) ^ 2)) * u 1 ^ 2 = _
    field_simp
    ring
  rw [hq]
  push_cast
  rfl

private theorem halfCubeQuadrantEvent_measurable (c : ℝ) :
    MeasurableSet (halfCubeQuadrantEvent c) := by
  unfold halfCubeQuadrantEvent
  exact measurableSet_lt (show Measurable (fun u : EuclideanSpace ℝ (Fin 2) =>
    c * (u 0 * u 1)) by fun_prop) measurable_const

theorem halfCubeLimitGaussian_oppositeSign (ε : ℝ) (hε : 0 ≤ ε) :
    ((halfCubeLimitGaussian ε : Measure (EuclideanSpace ℝ (Fin 2))) (halfCubeQuadrantEvent 1)).toReal =
      1 / 2 + Real.arcsin (halfCubeLimitCorrelation ε) / Real.pi := by
  let r := halfCubeLimitCorrelation ε
  let τ := halfCubeKappa ε ^ 2 / Real.pi
  let σ := Real.sqrt (1 - τ)
  have hs : 0 < σ := Real.sqrt_pos.2 (halfCubeLimitVariance_pos ε hε)
  have hr := halfCubeLimitCorrelation_mem ε hε
  rw [halfCubeLimitGaussian_eq_map ε hε, Measure.map_apply (measurable_halfCubeGaussianMap ε)
    (halfCubeQuadrantEvent_measurable 1)]
  have he : halfCubeGaussianMap ε ⁻¹' halfCubeQuadrantEvent 1 =
      {z : ℝ × ℝ | z.1 * negativeCorrelatedCoordinate r z < 0} := by
    ext z
    change (1 * (σ * z.1 * (σ * negativeCorrelatedCoordinate r z)) < 0) ↔
      z.1 * negativeCorrelatedCoordinate r z < 0
    have hmul : 1 * (σ * z.1 * (σ * negativeCorrelatedCoordinate r z)) =
        (σ * σ) * (z.1 * negativeCorrelatedCoordinate r z) := by ring
    rw [hmul]
    have hp := mul_pos hs hs
    simpa only [mul_zero] using (mul_lt_mul_iff_of_pos_left hp :
      (σ * σ) * (z.1 * negativeCorrelatedCoordinate r z) < (σ * σ) * 0 ↔ _)
  rw [he, independentStandardGaussians_oppositeSign hr.1 hr.2.le, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]
  have ha : 0 ≤ Real.arcsin r := Real.arcsin_nonneg.2 hr.1
  rw [ENNReal.toReal_ofReal (by positivity)]
  norm_num
  field_simp

theorem halfCubeLimitGaussian_arcsin_difference (ε : ℝ) (hε : 0 ≤ ε) :
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := halfCubeLimitGaussian ε
    (μ (halfCubeQuadrantEvent 1)).toReal - (μ (halfCubeQuadrantEvent (-1))).toReal =
      2 / Real.pi * Real.arcsin (halfCubeLimitCorrelation ε) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := halfCubeLimitGaussian ε
  let A := halfCubeQuadrantEvent 1
  let B := halfCubeQuadrantEvent (-1)
  let N : Set (EuclideanSpace ℝ (Fin 2)) := {u | u 0 * u 1 = 0}
  have hA : MeasurableSet A := halfCubeQuadrantEvent_measurable 1
  have hB : MeasurableSet B := halfCubeQuadrantEvent_measurable (-1)
  have hN : MeasurableSet N := by
    unfold N
    exact measurableSet_eq_fun
      (show Measurable (fun u : EuclideanSpace ℝ (Fin 2) => u 0 * u 1) by fun_prop) measurable_const
  have hnull : μ N = 0 := by
    exact measure_mono_null (fun u hu => mul_eq_zero.mp hu) (measure_union_null
      (halfCubeLimitGaussian_axis_null ε hε 0) (halfCubeLimitGaussian_axis_null ε hε 1))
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
  have hfirst : (μ A).toReal = _ := halfCubeLimitGaussian_oppositeSign ε hε
  calc
    _ = 2 * (μ A).toReal - 1 := by linarith only [hreal]
    _ = _ := by rw [hfirst]; ring

end Paper
