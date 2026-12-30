import Paper.HardCoordinateCompare
import Paper.HardCoordinateFactor
import Paper.GainEnergy

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

theorem exists_hardCoordinate (ε B : ℝ) (hε : 0 ≤ ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 16 ≤ N ∧
      ∀ T : ℕ, N ≤ T → ∀ (Q : Channel T) (μ : Fin T → ℝ) (γ : ℝ),
      PureLDP Q ε → Calibrated Q μ → Regular Q γ B →
      ∃ t : Fin T, hardCoordinateEnergy Q t ≤ (Real.sqrt T)⁻¹ ∧
        Real.sqrt T * μ t ≤ (∑ j, μ j) / Real.sqrt T + C / Real.sqrt T := by
  let L : ℝ := (2 + Real.exp ε) * B^2
  let U := Real.sqrt (Real.exp ε - 1)
  have hL : 0 ≤ L := by unfold L; positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * L^2)
  let N := max 16 M
  refine ⟨2 * L * U, by positivity, N, le_max_left _ _, ?_⟩
  intro T hTN Q μ γ hPriv hcal hr
  have ht₀ : 0 < T := by have := (le_max_left 16 M).trans hTN; omega
  have hTR : 0 < (T : ℝ) := by exact_mod_cast ht₀
  let S := Real.sqrt (T : ℝ)
  have hS : 0 < S := Real.sqrt_pos.2 hTR
  have hSS : S^2 = (T : ℝ) := Real.sq_sqrt hTR.le
  have hTL : 4 * L^2 < (T : ℝ) :=
    hM.trans_le (by exact_mod_cast (le_max_right 16 M).trans hTN)
  have hSL : 2 * L < S := by
    apply (sq_lt_sq₀ (mul_nonneg (by norm_num) hL) hS.le).1
    rw [hSS]
    nlinarith
  have hD : L / S⁻¹ < (T : ℝ) := by
    rw [div_inv_eq_mul, ← hSS, pow_two]
    exact mul_lt_mul_of_pos_right (by linarith) hS
  have hTotal : ∑ t, hardCoordinateEnergy Q t ≤ L :=
    (hardCoordinateEnergy_sum_le Q ε hPriv).trans
      (mul_le_mul_of_nonneg_left (reportEnergy_of_regular Q hr) (by positivity))
  obtain ⟨t, ht, hgain⟩ := exists_coordinate_with_gain_bound (hardCoordinateEnergy Q) μ
    (hardCoordinateEnergy_nonneg Q) (fun t => (hcal t).1.le) L S⁻¹ hTotal (inv_pos.mpr hS) hD
  refine ⟨t, ht, ?_⟩
  let G := (∑ j, μ j) / S
  have hG : 0 ≤ G := div_nonneg (Finset.sum_nonneg fun t _ => (hcal t).1.le) hS.le
  have hGU : G ≤ U := normalized_total_gain_le Q μ ε hε ht₀ hPriv hcal
  have hsum : ∑ t, μ t = G * S := by unfold G; field_simp
  have hden : 0 < (T : ℝ) - L * S := sub_pos.2 (by simpa [div_inv_eq_mul] using hD)
  have hm : μ t * ((T : ℝ) - L * S) ≤ ∑ j, μ j :=
    (le_div_iff₀ hden).1 (by simpa [div_inv_eq_mul] using hgain)
  have hmul := mul_le_mul_of_nonneg_left hm hS.le
  have hcalc : S * (∑ j, μ j) ≤ (G + (2 * L * G) / S) * ((T : ℝ) - L * S) := by
    rw [hsum, ← hSS]
    have hin : 0 ≤ G * L * (S - 2 * L) := mul_nonneg (mul_nonneg hG hL) (sub_nonneg.2 hSL.le)
    have he : (G + 2 * L * G / S) * (S^2 - L * S) =
        S * (G * S) + G * L * (S - 2 * L) := by
      field_simp
      ring
    rw [he]
    exact le_add_of_nonneg_right hin
  have he : S * μ t ≤ G + 2 * L * G / S := by
    apply (le_of_mul_le_mul_right ?_ hden)
    simpa only [mul_assoc] using hmul.trans hcalc
  exact he.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hGU (mul_nonneg (by norm_num) hL)) hS.le))

/-- The actual aggregate law under independent tilted inputs. -/
theorem tilted_aggregate_law (Q : Channel T) (n : ℕ) (t : Fin T) (θ : ℝ) (k : Counts n T) :
    pushMass counts (fun u : Matrix n T => ∏ j, tiltedOutputMass Q t θ (u j)) k =
      ∑ x : Matrix n T, (∏ j, tiltedInputMass t θ (x j)) * releaseMass Q x k := by
  classical
  have hp (u : Matrix n T) : (∏ j, tiltedOutputMass Q t θ (u j)) =
      ∑ x : Matrix n T, (∏ j, tiltedInputMass t θ (x j)) * outputWeight Q x u := by
    unfold tiltedOutputMass outputWeight
    simp only [← Finset.prod_mul_distrib]
    exact Fintype.prod_sum (fun j x => tiltedInputMass t θ x * Q.weight x (u j))
  unfold pushMass
  simp only [hp]
  calc
    _ = ∑ u : Matrix n T, ∑ x : Matrix n T,
        if counts u = k then (∏ j, tiltedInputMass t θ (x j)) * outputWeight Q x u else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : counts u = k <;> simp [hu]
    _ = _ := by
      rw [Finset.sum_comm]
      unfold releaseMass
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : counts u = k <;> simp [hu]

end Paper
