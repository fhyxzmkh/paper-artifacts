import Paper.RateTestingScalar

set_option autoImplicit false

namespace Paper

open Set

variable {n T : ℕ}

private theorem pushMass_id_eq {α : Type*} [Fintype α] (p : α → ℝ) : pushMass id p = p := by
  classical
  funext a
  simp [pushMass]

theorem jointRisk_lower_of_tiltedTV (Q : Channel T) (t : Fin T) (hn : 0 < n)
    {b : ℝ} (hb : b ∈ Icc (-1 : ℝ) 1)
    (h : TV (tiltedRelease Q n t b) (tiltedRelease Q n t (-b)) ≤ 1/2) :
    b^2 / 16 - 1 / (4 * (n : ℝ)) ≤ jointRisk n Q := by
  let _ : Nonempty (Fin T) := ⟨t⟩
  apply le_ciInf
  intro d
  have hh := twoPoint_released_worstLoss_lower Q t hn hb id (d t) d (fun _ => rfl)
  rw [pushMass_id_eq, pushMass_id_eq] at hh
  refine le_trans ?_ hh
  have hsq := mul_le_mul_of_nonneg_left (show (1 : ℝ)/2 ≤ 1 - TV
    (tiltedRelease Q n t b) (tiltedRelease Q n t (-b)) by linarith) (sq_nonneg b)
  linarith only [hsq]

theorem coordinateRisk_lower_of_tiltedTV (Q : Channel T) (t : Fin T) (hn : 0 < n)
    {b : ℝ} (hb : b ∈ Icc (-1 : ℝ) 1)
    (h : TV (pushMass (fun k : Counts n T => k t) (tiltedRelease Q n t b))
      (pushMass (fun k : Counts n T => k t) (tiltedRelease Q n t (-b))) ≤ 1/2) :
    b^2 / 16 - 1 / (4 * (n : ℝ)) ≤ coordinateRisk n Q := by
  let _ : Nonempty (Fin T) := ⟨t⟩
  apply le_ciInf
  intro d
  let F (k : Counts n T) := k t
  have hh := twoPoint_released_worstLoss_lower Q t hn hb F (d t) (coordinateAsJoint d) (fun _ => rfl)
  refine le_trans ?_ hh
  have hsq := mul_le_mul_of_nonneg_left (show (1 : ℝ)/2 ≤ 1 - TV
    (pushMass F (tiltedRelease Q n t b)) (pushMass F (tiltedRelease Q n t (-b))) by linarith)
    (sq_nonneg b)
  linarith only [hsq]

theorem coordinateRisk_lower_of_small_tilt (Q : Channel T) (t : Fin T) (hn : 0 < n)
    {μ : Fin T → ℝ} (hcal : Calibrated Q μ) {b : ℝ} (hb : b ∈ Icc (-1 : ℝ) 1)
    (htilt : Real.sqrt ((n : ℝ)*(b*μ t)^2) ≤ 1/2) :
    b^2 / 16 - 1 / (4 * (n : ℝ)) ≤ coordinateRisk n Q := by
  apply coordinateRisk_lower_of_tiltedTV Q t hn hb
  rw [tiltedRelease_target_count Q hcal, tiltedRelease_target_count Q hcal, neg_mul]
  have hm := ScalarRisk.calibrated_gain_mem_Icc hcal t
  have hAbs : |b*μ t| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hm.1]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr hb) hm.1).trans (by simpa using hm.2)
  exact (TV_sign_count_opposite_le n (abs_le.mp hAbs)).trans htilt

theorem jointRisk_lower_of_small_tilt (Q : Channel T) (t : Fin T) (hn : 0 < n)
    {μ : Fin T → ℝ} (hcal : Calibrated Q μ) {b : ℝ} (hb : b ∈ Icc (-1 : ℝ) 1)
    (htilt : Real.sqrt ((n : ℝ)*(b*μ t)^2) ≤ 1/4)
    (hnear : ∀ θ ∈ Icc (-1 : ℝ) 1, TV (tiltedRelease Q n t θ)
      (idealHardCoordinateMass Q t (θ*μ t)) ≤ 1/8) :
    b^2 / 16 - 1 / (4 * (n : ℝ)) ≤ jointRisk n Q := by
  apply jointRisk_lower_of_tiltedTV Q t hn hb
  have hb' : -b ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hm := ScalarRisk.calibrated_gain_mem_Icc hcal t
  have hAbs : |b*μ t| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hm.1]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr hb) hm.1).trans (by simpa using hm.2)
  have hMid := (idealHardCoordinate_oppositeTV_le (n := n) Q t (abs_le.mp hAbs)).trans htilt
  rw [← neg_mul] at hMid
  have h₁ := TV_triangle (tiltedRelease Q n t b) (idealHardCoordinateMass Q t (b*μ t))
    (tiltedRelease Q n t (-b))
  have h₂ := TV_triangle (idealHardCoordinateMass Q t (b*μ t))
    (idealHardCoordinateMass Q t ((-b)*μ t)) (tiltedRelease Q n t (-b))
  have h₃ := hnear (-b) hb'
  have hsym (p q : Counts n T → ℝ) : TV p q = TV q p := by
    unfold TV
    congr 1
    exact Finset.sum_congr rfl (fun k _ => abs_sub_comm (p k) (q k))
  rw [hsym] at h₃
  linarith only [h₁,h₂,hMid,hnear b hb,h₃]

end Paper
