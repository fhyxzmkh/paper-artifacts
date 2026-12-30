import Paper.GaussianPriceTable

set_option autoImplicit false

namespace Paper

open MeasureTheory Metric ProbabilityTheory Set Polynomial
open scoped Polynomial NNReal

theorem gaussianFirstResidual_eq_zero_iff_capacity {R : ℝ} (hR : 1 < R) (c : ℝ) :
    gaussianFirstResidual R c = 0 ↔ c = gaussianMomentCapacity 1 R := by
  have hφ (x : ℝ) : 0 < standardGaussianDensity x := by
    rw [standardGaussianDensity_eq]
    positivity
  have hS (x : ℝ) : 0 ≤ gaussianSurvival x :=
    integral_nonneg (fun _ => zero_le_one)
  have ha : 0 < R-1 := sub_pos.mpr hR
  have hCont : Continuous (gaussianFirstResidual R) :=
    ((continuous_standardGaussianDensity.sub (continuous_id.mul continuous_gaussianSurvival)).const_mul
      (R-1)).sub continuous_id
  constructor
  · intro hc
    have hc₀ : 0 ≤ c := by
      by_contra! hneg
      have hp : 0 < standardGaussianDensity c-c*gaussianSurvival c :=
        sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg hneg.le (hS c)).trans_lt (hφ c))
      unfold gaussianFirstResidual at hc
      linarith only [mul_pos ha hp,hneg,hc]
    exact (gaussianMomentCapacity_one_of_root hR hc₀ hc).symm
  · intro hc
    have h₀ : 0 ≤ gaussianFirstResidual R 0 := by
      simp only [gaussianFirstResidual,zero_mul,sub_zero]
      exact (mul_pos ha (hφ 0)).le
    have hr₀ : 0 ≤ R := zero_le_one.trans hR.le
    have hRneg : gaussianFirstResidual R R ≤ 0 := by
      have hp : standardGaussianDensity R-R*gaussianSurvival R ≤ 1 :=
        (sub_le_self _ (mul_nonneg hr₀ (hS R))).trans (standardGaussianDensity_le_one R)
      have ht := mul_le_mul_of_nonneg_left hp ha.le
      unfold gaussianFirstResidual
      linarith only [ht]
    obtain ⟨d,hd,hzero⟩ := intermediate_value_Icc' hr₀ hCont.continuousOn
      (show (0 : ℝ) ∈ Icc (gaussianFirstResidual R R) (gaussianFirstResidual R 0) from ⟨hRneg,h₀⟩)
    rwa [hc,gaussianMomentCapacity_one_of_root hR hd.1 hzero]

theorem gaussianFirstResidual_eq_zero_iff_momentValue {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    gaussianFirstResidual (Real.exp ε) c = 0 ↔ c = gaussianMomentValue ε 1 := by
  rw [gaussianMomentValue_eq_capacity hε.le]
  exact gaussianFirstResidual_eq_zero_iff_capacity (Real.one_lt_exp_iff.mpr hε) c

theorem gaussianCubic_four_equations {R a b d m : ℝ}
    (hR : 1 ≤ R) (hab : a < b) (hbd : b < d)
    (hMom : ∀ j : Fin 3, gaussianCubicMoment R a b d j.val =
      m^(j.val+1)*gaussianCubicMass R a b d)
    (hShift : gaussianCubicShift a b d m = 0) :
    let A := gaussianCubicPolynomial a b d
    (∀ j : Fin 3, (∫ x, (realHermitePolynomial (j.val+1)).eval x*
      gaussianThresholdWeight R A x ∂standardGaussian) /
        (∫ x, gaussianThresholdWeight R A x ∂standardGaussian) = m^(j.val+1)) ∧
      gaussianShiftPolynomialFunctional m A = 0 := by
  dsimp only
  constructor
  · intro j
    apply (div_eq_iff (gaussianThresholdWeight_integral_pos hR _).ne').mpr
    rw [gaussianThresholdWeight_cubic_moment R hab hbd,gaussianThresholdWeight_cubic_mass R hab hbd]
    exact hMom j
  · rw [gaussianShiftPolynomialFunctional_cubic,hShift]

theorem gaussianCubic_excludes_larger_gain {R a b d m u : ℝ} (hR : 1 < R)
    (hab : a < b) (hbd : b < d) (hm : 0 ≤ m)
    (hMom : ∀ j : Fin 3, gaussianCubicMoment R a b d j.val =
      m^(j.val+1)*gaussianCubicMass R a b d)
    (hShift : gaussianCubicShift a b d m = 0)
    (hfloor : 0 < gaussianCubicDerivativeFloor a b d) (hu : m < u) :
    u ∉ momentCurveGains (gaussianMomentBody 3 R) := by
  intro hMem
  have h := (gaussianMomentCapacity_pos_and_isGreatest (by decide : 0 < 3) hR).2.2 hMem
  rw [gaussianMomentCapacity_three_of_root hR hab hbd hm hMom hShift hfloor] at h
  exact hu.not_ge h

theorem existsUnique_zero_and_bijective_of_root_box
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : E → E) (J : E → E →L[ℝ] E) (B : E →L[ℝ] E) (center : E)
    {a : ℝ} (ha : 0 < a) {q : ℝ≥0}
    (hD : ∀ x ∈ closedBall center a, HasFDerivAt F (J x) x)
    (hJ : ∀ x ∈ closedBall center a, ‖ContinuousLinearMap.id ℝ E-B.comp (J x)‖₊ ≤ q)
    (hres : ‖B (F center)‖+(q : ℝ)*a < a) :
    Function.Bijective B ∧ (∃! x, x ∈ closedBall center a ∧ F x = 0) := by
  have hq : q < 1 := by
    by_contra! hn
    have hn' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hn
    have hmul := mul_le_mul_of_nonneg_right hn' ha.le
    linarith only [hmul,hres,norm_nonneg (B (F center))]
  have hB := injective_of_small_right_residual B (J center) hq
    (hJ center (mem_closedBall_self ha.le))
  exact ⟨⟨hB, (LinearMap.injective_iff_surjective (f := B.toLinearMap)).mp hB⟩,
    existsUnique_zero_of_root_box F J B center ha.le hq hD hJ hres.le⟩

theorem gaussianFigure1A_multiplier_mem_interval :
    (gaussianMomentValue 4 1/gaussianMomentValue 4 3)^2 ∈ Icc (2.2953441 : ℝ) 2.2953443 := by
  let i : Fin 4 := 2
  have h := gaussianMomentPremium_mem_certified_interval i
  have he : (gaussianCertEpsilon i : ℝ) = 4 := by norm_num [i,gaussianCertEpsilon]
  have hl : (gaussianPremiumShownLower i : ℝ) = 129.53441 := by
    norm_num [i,gaussianPremiumShownLower]
  have hu : (gaussianPremiumShownUpper i : ℝ) = 129.53443 := by
    norm_num [i,gaussianPremiumShownUpper]
  rw [he,hl,hu] at h
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

theorem gaussianFigure1A_multiplier_rounding :
    |(gaussianMomentValue 4 1/gaussianMomentValue 4 3)^2-(2.295 : ℝ)| < 1/2000 := by
  obtain ⟨hl,hu⟩ := gaussianFigure1A_multiplier_mem_interval
  exact abs_lt.mpr ⟨by linarith only [hl],by linarith only [hu]⟩

end Paper

