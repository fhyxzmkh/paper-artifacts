import Paper.HardCoordinateSelection

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

noncomputable def idealHardCoordinateMass (Q : Channel T) (t : Fin T) (a : ℝ)
    (k : Counts n T) : ℝ :=
  ScalarRisk.countMass a (fun _ => true) (k t) *
    pushMass restCounts (fun z : Fin n → Remaining t → Bool => ∏ j, restReportMass Q t (z j))
      (fun s : Remaining t => k s.val)

/-- The hard-coordinate approximation, including the choice of one coordinate
independent of the tilt parameter, with an explicit finite threshold. -/
theorem hardCoordinateLemma {ε γ B : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    ∃ C E : ℝ, 0 < C ∧ 0 ≤ E ∧ ∃ N : ℕ, 16 ≤ N ∧
      ∀ n T : ℕ, 2 ≤ n → N ≤ T → ∀ Q : Channel T, ∀ μ : Fin T → ℝ,
      PureLDP Q ε → Calibrated Q μ → Regular Q γ B →
      (∃ t : Fin T, hardCoordinateEnergy Q t ≤ (Real.sqrt T)⁻¹ ∧
        Real.sqrt T * μ t ≤ (∑ j, μ j) / Real.sqrt T + E / Real.sqrt T) ∧
      ∀ t : Fin T, hardCoordinateEnergy Q t ≤ (Real.sqrt T)⁻¹ →
        ∀ θ : ℝ, θ ∈ Set.Icc (-1 : ℝ) 1 →
        TV (fun k : Counts n T =>
          ∑ x : Matrix n T, (∏ j, tiltedInputMass t θ (x j)) * releaseMass Q x k)
          (idealHardCoordinateMass Q t (θ * μ t)) ≤
          C * (((Real.sqrt (Real.sqrt T))⁻¹) + (Real.sqrt n)⁻¹) := by
  obtain ⟨E, hE, N, hN, hSel⟩ := exists_hardCoordinate ε B hε.le
  obtain ⟨C, hC, hTV⟩ := hardCoordinate_TV_bound (B := B) hε hγ hγ₁
  refine ⟨C, E, hC, hE, N, hN, ?_⟩
  intro n T hn hT Q μ hPriv hcal hr
  refine ⟨hSel T hT Q μ γ hPriv hcal hr, ?_⟩
  intro t ht θ hθ
  have hTR : 16 ≤ (T : ℝ) := by exact_mod_cast hN.trans hT
  have hs : 4 ≤ Real.sqrt (T : ℝ) := by
    have h := Real.sqrt_le_sqrt hTR
    rw [show Real.sqrt (16 : ℝ) = 4 by norm_num] at h
    exact h
  have ht' : hardCoordinateEnergy Q t ≤ 1/4 :=
    ht.trans (by simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 4) hs)
  have hg : μ t ≤ 1 / 2 := by
    have he := (gain_sq_le_hardCoordinateEnergy Q μ hcal t).trans ht'
    have hμ₀ := (hcal t).1.le
    nlinarith
  have ha : |θ * μ t| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (hcal t).1.le]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr hθ) (hcal t).1.le).trans (by linarith)
  have hbound := hTV n hn Q μ hPriv hr hcal t ht' θ hθ ha
  have hf :
      (pushMass counts (fun u : Matrix n T => ∏ j, tiltedOutputMass Q t θ (u j))) =
        fun k => ∑ x : Matrix n T, (∏ j, tiltedInputMass t θ (x j)) * releaseMass Q x k :=
    funext (tilted_aggregate_law Q n t θ)
  have hG :
      (pushMass counts (fun u : Matrix n T =>
        ∏ j, (comparisonReportLaw Q t (θ * μ t) ha).weight (u j))) =
        idealHardCoordinateMass Q t (θ * μ t) :=
    funext (comparisonReport_counts_split Q t (θ * μ t) ha)
  rw [hf, hG] at hbound
  have hscale : Real.sqrt (hardCoordinateEnergy Q t) ≤ (Real.sqrt (Real.sqrt T))⁻¹ := by
    exact (Real.sqrt_le_sqrt ht).trans_eq (Real.sqrt_inv _)
  exact hbound.trans (mul_le_mul_of_nonneg_left (add_le_add hscale le_rfl) hC.le)

end Paper
