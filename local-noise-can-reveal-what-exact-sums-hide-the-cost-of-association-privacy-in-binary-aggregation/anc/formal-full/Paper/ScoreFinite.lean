import Paper.ScorePrior

open scoped BigOperators Interval
open MeasureTheory

set_option autoImplicit false

namespace Paper.Score

/-- A smoothly parameterized finite observation law and its logarithmic
derivative on a closed localization interval. -/
structure FiniteLikelihood (Y : Type*) [Fintype Y] (a : ℝ) where
  mass : ℝ → Y → ℝ
  score : ℝ → Y → ℝ
  mass_derivative : ∀ θ ∈ Set.Icc (-a) a, ∀ k,
    HasDerivAt (fun z => mass z k) (mass θ k * score θ k) θ
  mass_nonneg : ∀ θ ∈ Set.Icc (-a) a, ∀ k, 0 ≤ mass θ k
  mass_sum : ∀ θ ∈ Set.Icc (-a) a, (∑ k, mass θ k) = 1
  score_continuous : ∀ k, ContinuousOn (fun θ => score θ k) (Set.Icc (-a) a)
  score_mean_zero : ∀ θ ∈ Set.Icc (-a) a, (∑ k, mass θ k * score θ k) = 0

namespace FiniteLikelihood

variable {Y : Type*} [Fintype Y] {a : ℝ} (L : FiniteLikelihood Y a)

private theorem continuousOn_mass (k : Y) :
    ContinuousOn (fun θ => L.mass θ k) (Set.Icc (-a) a) :=
  fun θ hθ => (L.mass_derivative θ hθ k).continuousAt.continuousWithinAt

private noncomputable def jointDensity (θ : ℝ) (k : Y) : ℝ :=
  priorAmplitude a θ ^ 2 * L.mass θ k

private noncomputable def scoreFactor (θ : ℝ) (k : Y) : ℝ :=
  2 * priorSlope a θ + priorAmplitude a θ * L.score θ k

private theorem jointDensity_hasDerivAt {θ : ℝ} (hθ : θ ∈ Set.Icc (-a) a)
    (k : Y) :
    HasDerivAt (fun z => jointDensity L z k)
      (L.mass θ k * priorAmplitude a θ * scoreFactor L θ k) θ := by
  have hd := ((priorAmplitude_hasDerivAt a θ).pow 2).mul (L.mass_derivative θ hθ k)
  convert hd using 1
  · funext z
    rfl
  · simp only [scoreFactor, Pi.pow_apply, Nat.cast_ofNat]
    ring

private theorem continuousOn_scoreFactor (k : Y) :
    ContinuousOn (fun θ => scoreFactor L θ k) (Set.Icc (-a) a) :=
  (continuous_const.mul (continuous_priorSlope a)).continuousOn.add
    ((continuous_priorAmplitude a).continuousOn.mul (L.score_continuous k))

private noncomputable def errorScoreMoment (d : Y → ℝ) (θ : ℝ) : ℝ :=
  ∑ k, L.mass θ k * (priorAmplitude a θ * (d k - θ)) * scoreFactor L θ k

private theorem continuousOn_errorScoreMoment (d : Y → ℝ) :
    ContinuousOn (errorScoreMoment L d) (Set.Icc (-a) a) := by
  unfold errorScoreMoment
  have hterm (k : Y) :
      ContinuousOn (fun θ => L.mass θ k * (priorAmplitude a θ * (d k - θ)) *
        scoreFactor L θ k) (Set.Icc (-a) a) :=
    ((L.continuousOn_mass k).mul ((continuous_priorAmplitude a).mul
      (continuous_const.sub continuous_id)).continuousOn).mul (L.continuousOn_scoreFactor k)
  exact continuousOn_finsetSum Finset.univ (fun k _ => hterm k)

/-- Integration by parts in the localized experiment gives unit expectation
of the estimation error times the joint score. -/
theorem error_score_identity (ha : 0 < a) (d : Y → ℝ) :
    (∫ θ in -a..a, errorScoreMoment L d θ) = 1 := by
  let F (θ : ℝ) := ∑ k, (d k - θ) * jointDensity L θ k
  let F' (θ : ℝ) := -(priorAmplitude a θ ^ 2) + errorScoreMoment L d θ
  have horder : -a ≤ a := by linarith
  have hF (θ : ℝ) (hθ : θ ∈ Set.uIcc (-a) a) : HasDerivAt F (F' θ) θ := by
    rw [Set.uIcc_of_le horder] at hθ
    have hprod (k : Y) :=
      ((hasDerivAt_const θ (d k)).sub (hasDerivAt_id θ)).mul
        (L.jointDensity_hasDerivAt hθ k)
    have hDeriv := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hprod k)
    convert hDeriv using 1
    · funext z
      rfl
    · have he (k : Y) :
          (0 - 1) * jointDensity L θ k +
              (d k - θ) * (L.mass θ k * priorAmplitude a θ * scoreFactor L θ k) =
            -(priorAmplitude a θ ^ 2 * L.mass θ k) +
              L.mass θ k * (priorAmplitude a θ * (d k - θ)) * scoreFactor L θ k := by
          unfold jointDensity
          ring
      change F' θ = ∑ k, ((0 - 1) * jointDensity L θ k +
        (d k - θ) * (L.mass θ k * priorAmplitude a θ * scoreFactor L θ k))
      simp_rw [he, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
        L.mass_sum θ hθ, mul_one]
      rfl
  have hA : IntervalIntegrable (fun θ => priorAmplitude a θ ^ 2) volume (-a) a :=
    ((continuous_priorAmplitude a).pow 2).intervalIntegrable _ _
  have hM : IntervalIntegrable (errorScoreMoment L d) volume (-a) a := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le horder]
    exact L.continuousOn_errorScoreMoment d
  have hFi : IntervalIntegrable F' volume (-a) a := hA.neg.add hM
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hFi
  change (∫ θ in -a..a, (-(fun u => priorAmplitude a u ^ 2)) θ + errorScoreMoment L d θ) =
    F a - F (-a) at hFTC
  rw [intervalIntegral.integral_add hA.neg hM] at hFTC
  change (∫ θ in -a..a, -(priorAmplitude a θ ^ 2)) +
    (∫ θ in -a..a, errorScoreMoment L d θ) = F a - F (-a) at hFTC
  rw [intervalIntegral.integral_neg, integral_priorAmplitude_sq ha] at hFTC
  simp [F, jointDensity, priorAmplitude_left ha, priorAmplitude_right ha] at hFTC
  linarith

private noncomputable def riskMoment (d : Y → ℝ) (θ : ℝ) : ℝ :=
  ∑ k, L.mass θ k * (priorAmplitude a θ * (d k - θ)) ^ 2

noncomputable def localizedBayesRisk (d : Y → ℝ) : ℝ :=
  ∫ θ in -a..a, riskMoment L d θ

private noncomputable def jointInfoMoment (θ : ℝ) : ℝ :=
  ∑ k, L.mass θ k * scoreFactor L θ k ^ 2

private theorem jointInfoMoment_eq (θ : ℝ) (hθ : θ ∈ Set.Icc (-a) a) :
    jointInfoMoment L θ =
      4 * priorSlope a θ ^ 2 + priorAmplitude a θ ^ 2 * (∑ k, L.mass θ k * (L.score θ k)^2) := by
  let A := priorAmplitude a θ
  let D := priorSlope a θ
  let M := L.mass θ
  let s := L.score θ
  have h (k : Y) : M k * (2 * D + A * s k) ^ 2 =
      4 * D ^ 2 * M k + (4 * D * A) * (M k * s k) + A ^ 2 * (M k * s k ^ 2) := by ring
  change (∑ k, M k * (2 * D + A * s k) ^ 2) =
    4 * D ^ 2 + A ^ 2 * (∑ k, M k * s k ^ 2)
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  change 4 * D ^ 2 * (∑ k, L.mass θ k) + (4 * D * A) *
    (∑ k, L.mass θ k * L.score θ k) + _ = _
  rw [L.mass_sum θ hθ, L.score_mean_zero θ hθ, mul_one, mul_zero, add_zero]

private theorem continuousOn_riskMoment (d : Y → ℝ) :
    ContinuousOn (riskMoment L d) (Set.Icc (-a) a) := by
  unfold riskMoment
  have hterm (k : Y) :
      ContinuousOn (fun θ => L.mass θ k * (priorAmplitude a θ * (d k - θ)) ^ 2) (Set.Icc (-a) a) :=
    (L.continuousOn_mass k).mul (((continuous_priorAmplitude a).mul
      (continuous_const.sub continuous_id)).pow 2).continuousOn
  exact continuousOn_finsetSum Finset.univ (fun k _ => hterm k)

private theorem continuousOn_jointInfoMoment :
    ContinuousOn (jointInfoMoment L) (Set.Icc (-a) a) := by
  unfold jointInfoMoment
  have hterm (k : Y) :
      ContinuousOn (fun θ => L.mass θ k * scoreFactor L θ k ^ 2) (Set.Icc (-a) a) :=
    (L.continuousOn_mass k).mul ((L.continuousOn_scoreFactor k).pow 2)
  exact continuousOn_finsetSum Finset.univ (fun k _ => hterm k)

/-- The localized Bayes lower bound from the prior and observation information. -/
theorem bayesRisk_lower (ha : 0 < a) (U : ℝ) (hU : 0 ≤ U)
    (hInfoBound : ∀ θ ∈ Set.Icc (-a) a, (∑ k, L.mass θ k * (L.score θ k)^2) ≤ U)
    (d : Y → ℝ) :
    (U + Real.pi ^ 2 / a ^ 2)⁻¹ ≤
      localizedBayesRisk L d := by
  have horder : -a ≤ a := by linarith
  let B := U + Real.pi ^ 2 / a ^ 2
  let c := B⁻¹
  have hB : 0 < B := by dsimp [B]; positivity
  have hRisk : IntervalIntegrable (riskMoment L d) volume (-a) a := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le horder]
    exact L.continuousOn_riskMoment d
  have hCross : IntervalIntegrable (errorScoreMoment L d) volume (-a) a := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le horder]
    exact L.continuousOn_errorScoreMoment d
  have hInfo : IntervalIntegrable (jointInfoMoment L) volume (-a) a := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le horder]
    exact L.continuousOn_jointInfoMoment
  have hIp : IntervalIntegrable (fun θ => 4 * priorSlope a θ ^ 2) volume (-a) a :=
    (continuous_const.mul ((continuous_priorSlope a).pow 2)).intervalIntegrable _ _
  have hAp : IntervalIntegrable (fun θ => priorAmplitude a θ ^ 2) volume (-a) a :=
    ((continuous_priorAmplitude a).pow 2).intervalIntegrable _ _
  have hUpper : (∫ θ in -a..a, jointInfoMoment L θ) ≤ B := by
    calc
      _ ≤ ∫ θ in -a..a, 4 * priorSlope a θ ^ 2 + U * priorAmplitude a θ ^ 2 := by
        refine intervalIntegral.integral_mono_on horder hInfo (hIp.add (hAp.const_mul U)) ?_
        intro θ hθ
        rw [L.jointInfoMoment_eq θ hθ, mul_comm U]
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
          (hInfoBound θ hθ) (sq_nonneg _))
      _ = B := by
        rw [intervalIntegral.integral_add hIp (hAp.const_mul U),
          intervalIntegral.integral_const_mul U (fun θ => priorAmplitude a θ ^ 2),
          integral_prior_information ha, integral_priorAmplitude_sq ha, mul_one]
        exact add_comm _ _
  have hNon : 0 ≤ ∫ θ in -a..a, ∑ k, L.mass θ k *
      (priorAmplitude a θ * (d k - θ) - c * scoreFactor L θ k) ^ 2 :=
    intervalIntegral.integral_nonneg horder fun θ hθ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (L.mass_nonneg θ hθ k) (sq_nonneg _)
  have hexpand (θ : ℝ) :
      (∑ k, L.mass θ k *
        (priorAmplitude a θ * (d k - θ) - c * scoreFactor L θ k)^2) =
      riskMoment L d θ - 2 * c * errorScoreMoment L d θ +
        c^2 * jointInfoMoment L θ := by
    simp only [riskMoment, errorScoreMoment, jointInfoMoment, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hexpand] at hNon
  rw [intervalIntegral.integral_add (hRisk.sub (hCross.const_mul (2 * c))) (hInfo.const_mul (c^2)),
    intervalIntegral.integral_sub hRisk (hCross.const_mul (2 * c)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, L.error_score_identity ha d,
    mul_one] at hNon
  have hR : 0 ≤ localizedBayesRisk L d - 2 * c + c^2 * B :=
    hNon.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hUpper (sq_nonneg c)))
  have hc : c^2 * B = c := by
    dsimp [c]
    field_simp [hB.ne']
  rw [hc] at hR
  change c ≤ localizedBayesRisk L d
  linarith

theorem localizedBayesRisk_eq_weighted (d : Y → ℝ) :
    localizedBayesRisk L d =
      ∫ θ in -a..a, priorAmplitude a θ ^ 2 * (∑ k, L.mass θ k * (d k - θ)^2) := by
  unfold localizedBayesRisk riskMoment
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end FiniteLikelihood

end Paper.Score
