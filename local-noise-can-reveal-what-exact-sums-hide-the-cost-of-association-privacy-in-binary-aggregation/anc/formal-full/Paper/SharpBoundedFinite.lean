import Paper.FiniteNormalLower
import Paper.RateTestingScalar
import Paper.SharpHighLower

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

private theorem tiltedRelease_clipped_population_loss (Q : Channel T) (t : Fin T) (hn : 0 < n)
    (d : JointDecoder n T) {θ ρ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (hρ : 0 < ρ) :
    ∑ k : Counts n T, tiltedRelease Q n t θ k *
      (localizedSignClip 1 (2*d t k-1)-θ)^2 ≤
      4*(1+ρ)*worstLoss Q d+(1+ρ⁻¹)/(n : ℝ) := by
  have hg (k : Counts n T) : 0 ≤ tiltedRelease Q n t θ k :=
    pushMass_nonneg_of_nonneg counts _
      (fun y => Finset.prod_nonneg fun j _ => tiltedOutputMass_nonneg Q t hθ (y j)) k
  refine (Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
    (localizedSignClip_squared hθ (2*d t k-1)) (hg k))).trans ?_
  rw [tiltedRelease, sum_pushMass_expectation]
  exact reportTarget_loss_bound Q t hθ hρ hn d

theorem boundedInformation_finite_joint_lower (Q : Channel T) (t : Fin T)
    (hn : 0 < n) {m ρ e τ : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) (hρ : 0 < ρ)
    (hComp : ∀ θ ∈ Set.Icc (-1 : ℝ) 1, TV (tiltedRelease Q n t θ)
      (idealHardCoordinateMass Q t (θ*m)) ≤ e)
    (hτ : ∀ θ ∈ Set.Icc (-1 : ℝ) 1, signCountNormalL1 n (fun _ => m*θ) ≤ τ) :
    (normalMinimax (Real.sqrt n*m) - ((1+ρ⁻¹)/(n : ℝ)+8*e+4*τ))/(4*(1+ρ)) ≤ jointRisk n Q := by
  let _ : Nonempty (Fin T) := ⟨t⟩
  apply le_ciInf
  intro d
  let f (k : Counts n T) := localizedSignClip 1 (2*d t k-1)
  have hf (k : Counts n T) : f k ∈ Set.Icc (-1 : ℝ) 1 := localizedSignClip_mem zero_le_one _
  obtain ⟨c,hc,hCount⟩ := idealHardCoordinate_count_decision Q t f hf
  let W := 4*(1+ρ)*worstLoss Q d+(1+ρ⁻¹)/(n : ℝ)+8*e
  have hLoss (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
      ∑ k, Score.observedMass n m θ k*(c k-θ)^2 ≤ W := by
    have hmθ : |m*θ| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hm.1]
      exact ((mul_le_mul_of_nonneg_left (abs_le.mpr hθ) hm.1).trans_eq (mul_one m)).trans hm.2
    refine (hCount m θ hmθ).trans ?_
    have h := finite_bounded_loss_TV_le (idealHardCoordinateMass Q t (θ*m)) (tiltedRelease Q n t θ)
      (fun k => (f k-θ)^2) (by norm_num : (0 : ℝ) ≤ 4) (fun k => signedSquare_loss_bound (hf k) hθ)
    rw [TV_symm] at h
    have hE := mul_le_mul_of_nonneg_left (hComp θ hθ) (by norm_num : (0 : ℝ) ≤ 2*4)
    have hPop := tiltedRelease_clipped_population_loss Q t hn d hθ hρ
    dsimp only [W]
    linarith only [h,hE,hPop]
  have hN := normalMinimax_lower_of_population_count_rule hn m W τ c hc hτ hLoss
  refine (div_le_iff₀ (show 0 < 4*(1+ρ) by positivity)).mpr ?_
  dsimp only [W] at hN
  change _ ≤ worstLoss Q d * (4*(1+ρ))
  rw [mul_comm (worstLoss Q d)]
  linarith only [hN]

theorem boundedInformation_finite_coordinate_lower (Q : Channel T) (t : Fin T)
    (hn : 0 < n) {μ : Fin T → ℝ} (hCal : Calibrated Q μ) {ρ τ : ℝ} (hρ : 0 < ρ)
    (hτ : ∀ θ ∈ Set.Icc (-1 : ℝ) 1, signCountNormalL1 n (fun _ => μ t*θ) ≤ τ) :
    (normalMinimax (Real.sqrt n*μ t) - ((1+ρ⁻¹)/(n : ℝ)+4*τ))/(4*(1+ρ)) ≤
      coordinateRisk n Q := by
  let _ : Nonempty (Fin T) := ⟨t⟩
  apply le_ciInf
  intro d
  let f (k : Fin (n+1)) := localizedSignClip 1 (2*d t k-1)
  let W := 4*(1+ρ)*worstLoss Q (coordinateAsJoint d)+(1+ρ⁻¹)/(n : ℝ)
  have hf (k : Fin (n+1)) : f k ∈ Set.Icc (-1 : ℝ) 1 := localizedSignClip_mem zero_le_one _
  have hLoss (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
      ∑ k, Score.observedMass n (μ t) θ k*(f k-θ)^2 ≤ W := by
    simp_rw [Score.observedMass_eq_countMass]
    rw [mul_comm (μ t) θ, ← tiltedRelease_target_count Q hCal t θ, sum_pushMass_expectation]
    exact tiltedRelease_clipped_population_loss Q t hn (coordinateAsJoint d) hθ hρ
  have hN := normalMinimax_lower_of_population_count_rule hn (μ t) W τ f hf hτ hLoss
  refine (div_le_iff₀ (show 0 < 4*(1+ρ) by positivity)).mpr ?_
  dsimp only [W] at hN
  change _ ≤ worstLoss Q (coordinateAsJoint d) * (4*(1+ρ))
  rw [mul_comm (worstLoss Q (coordinateAsJoint d))]
  linarith only [hN]

end Paper
