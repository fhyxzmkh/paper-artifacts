import V8Math.SignedProtocol

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

variable {n k : ℕ}

def signedSamplePilot (x : SignedSite n k → ℝ) := (∑ i, x (Sum.inl i))/n

def signedGroupContrast (x : SignedSite n k → ℝ) (j : Fin k) :=
  rowRead signedContrast4 (fun i => x (Sum.inr (j,i)))

def signedGroupTotal (x : SignedSite n k → ℝ) (j : Fin k) :=
  rowRead signedTotal2 (fun i => x (Sum.inr (j,i)))

def signedSampleWeight (x : SignedSite n k → ℝ) (j : Fin k) :=
  signedWeight 2 0.497 (signedGroupContrast x j)

def signedIdeal (y : ℝ) (x : SignedSite n k → ℝ) :=
  signedSamplePilot x +
    (capBiasUnit*y/k)*(∑ j, signedSampleWeight x j *
      (signedGroupTotal x j-√2*signedSamplePilot x))

theorem signed_pilot_read {y : ℝ} (hn : 0 < n) (z : noSeed.space × (SignedSite n k → ℝ)) :
    pilotAnswers (signedAdaptivePlan n k y) z (some none)/√(n:ℝ) = signedSamplePilot z.2 := by
  have hcast : (0:ℝ) < n := by exact_mod_cast hn
  change rowRead (signedPilotRow n k) z.2 / √(n:ℝ) = _
  rw [rowRead,Fintype.sum_sum_type]
  simp only [signedPilotRow,zero_mul,Finset.sum_const_zero,add_zero,← Finset.mul_sum,
    signedSamplePilot]
  have hs : √(n:ℝ) ≠ 0 := (Real.sqrt_pos_of_pos hcast).ne'
  rw [one_div,mul_comm,← div_eq_mul_inv,div_div,← sq,Real.sq_sqrt hcast.le]

theorem signed_group_read {y : ℝ} (z : noSeed.space × (SignedSite n k → ℝ)) :
    signedScores (pilotAnswers (signedAdaptivePlan n k y) z) = signedGroupContrast z.2 := by
  funext j
  change rowRead (signedGroupRow n k j) z.2 = _
  classical
  rw [rowRead,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [signedGroupRow,zero_mul,Finset.sum_const_zero,zero_add]
  have h (g : Fin k) : (∑ i, (if g=j then signedContrast4 i else 0)*z.2 (Sum.inr (g,i))) =
      if g=j then signedGroupContrast z.2 j else 0 := by
    by_cases hj : g=j
    · subst g
      simp only [ite_true,signedGroupContrast,rowRead]
    · simp [hj]
  simp_rw [h]
  simp

theorem signed_adaptive_output {y : ℝ} (hn : 0 < n) (z : noSeed.space × (SignedSite n k → ℝ)) :
    planOutput (signedAdaptivePlan n k y) z = clipLocation
      (if 213 ≤ signedWeightEnergy (signedGroupContrast z.2) then signedIdeal y z.2
        else signedSamplePilot z.2) := by
  let D := signedGroupContrast z.2
  let A := pilotAnswers (signedAdaptivePlan n k y) z
  let B := secondAnswers (signedAdaptivePlan n k y) z
  have hD : signedScores A = D := signed_group_read z
  have hA : A (some none)/√(n:ℝ) = signedSamplePilot z.2 := signed_pilot_read hn z
  change clipLocation (signedDecode n y A B) = _
  apply congrArg clipLocation
  unfold signedDecode
  rw [hD,hA]
  by_cases ht : 213 ≤ signedWeightEnergy D
  · rw [ite_eq_left ht,ite_eq_left ht]
    have hB : B none = rowRead (signedNormalizedRow n D) z.2 := by
      change rowRead (if 213 ≤ signedWeightEnergy (signedScores A)
        then signedNormalizedRow n (signedScores A) else 0) z.2 = _
      rw [hD,ite_eq_left ht]
    rw [hB,signed_normalized_read (lt_of_lt_of_le (by norm_num) ht)]
    unfold signedIdeal
    change signedSamplePilot z.2 +
      (capBiasUnit*y/k)*(∑ j, signedSampleWeight z.2 j*signedGroupTotal z.2 j -
        √2*signedSamplePilot z.2*∑ j, signedSampleWeight z.2 j) = _
    have hsum : (∑ j, signedSampleWeight z.2 j*(√2*signedSamplePilot z.2)) =
        √2*signedSamplePilot z.2*∑ j, signedSampleWeight z.2 j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp only [mul_sub,Finset.sum_sub_distrib,hsum]
  · rw [ite_eq_right ht,ite_eq_right ht]

theorem signed_actual_loss_le {y μ : ℝ} (hn : 0 < n) (hμ : μ ∈ Icc (-1:ℝ) 1)
    (z : noSeed.space × (SignedSite n k → ℝ)) :
    (planOutput (signedAdaptivePlan n k y) z-μ)^2 ≤
      (signedIdeal y z.2-μ)^2 +
        if signedWeightEnergy (signedGroupContrast z.2) < 213 then (signedSamplePilot z.2-μ)^2 else 0 := by
  rw [signed_adaptive_output hn]
  by_cases h : 213 ≤ signedWeightEnergy (signedGroupContrast z.2)
  · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h),add_zero]
    exact clipLocation_sq hμ _
  · rw [ite_eq_right h,ite_eq_left (lt_of_not_ge h)]
    exact (clipLocation_sq hμ _).trans (le_add_of_nonneg_left (sq_nonneg _))

end
end V8.RealModel


