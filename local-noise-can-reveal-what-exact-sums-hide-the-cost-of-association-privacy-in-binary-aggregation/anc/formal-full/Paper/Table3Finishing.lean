import Paper.ExactTableRisk
import Paper.Table3Leakage
import Paper.Table3LeakageArithmetic
import Paper.ScalarRisk

set_option autoImplicit false

namespace Paper

theorem exactTable3_mask_risk_of_gain (i : Fin 5) (q : MaskLaw (exactTable3 i).columns)
    (hcal : Calibrated q.channel (fun _ => 6 / ((exactTable3 i).columns : ℝ))) :
    jointRisk (exactTable3 i).users q.channel ≤ ((exactTable3 i).maskUpper : ℝ) ∧
      coordinateRisk (exactTable3 i).users q.channel ≤ ((exactTable3 i).maskUpper : ℝ) := by
  let r := exactTable3 i
  let g : ℝ := 6 / (r.columns : ℝ)
  have hn : 0 < r.users := by fin_cases i <;> decide
  have hT : 0 < r.columns := by fin_cases i <;> decide
  let _ : Nonempty (Fin r.columns) := ⟨⟨0, hT⟩⟩
  have hg : g ∈ Set.Icc (0 : ℝ) 1 := by fin_cases i <;> norm_num [g, r, exactTable3]
  have hg₀ : g ≠ 0 := by unfold g; positivity
  have hInv := ScalarRisk.Rn_le_inversion hn hg hg₀
  have he : (1 - g^2) / (4 * (r.users : ℝ) * g^2) = (exactTableVariance r : ℝ) := by
    have hTR : (r.columns : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    have hnR : (r.users : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold g exactTableVariance
    push_cast
    field_simp
    ring
  rw [he] at hInv
  have hB : (exactTableVariance r : ℝ) ≤ (r.maskUpper : ℝ) := by
    exact_mod_cast (exactTable3_outward_risk_arithmetic i).1
  have hJ := ScalarRisk.jointRisk_mask_eq_max (n := r.users) hT hcal
  have hC := ScalarRisk.coordinateRisk_calibrated_eq_max (n := r.users) hT hcal
  rw [ciSup_const] at hJ hC
  exact ⟨hJ.le.trans (hInv.trans hB), hC.le.trans (hInv.trans hB)⟩

/-- The exact box, moment and residual-energy certificates imply the stated finite
feedback and risk bounds for the corresponding witness row. -/
theorem exactTable3_witness_of_layer_certificate (i : Fin 5) (q : MaskLaw (exactTable3 i).columns)
    (hPriv : PureLDP q.channel 4)
    (hbox : ∀ u, (1 / 7 : ℝ) ≤ q.density u)
    (hmom : ∀ I : Finset (Fin (exactTable3 i).columns), I.card ≤ (exactTable3 i).order →
      q.moment I = (6 / ((exactTable3 i).columns : ℝ))^I.card)
    (hμ : ∀ _ : Fin (exactTable3 i).columns, 0 ≤ (6 / ((exactTable3 i).columns : ℝ)) ∧
      6 / ((exactTable3 i).columns : ℝ) ≤ 1)
    (hC : uniformMean (fun u => (q.density u -
      (productMask (fun _ => 6 / ((exactTable3 i).columns : ℝ)) hμ).density u)^2) ≤
      exactTable3_residualBound i) :
    PureLDP q.channel 4 ∧ Calibrated q.channel (fun _ => 6 / ((exactTable3 i).columns : ℝ)) ∧
      Dfb q (exactTable3 i).users ≤ (((2 : ℝ) ^ (exactTable3 i).feedbackBits)⁻¹) ∧
      jointRisk (exactTable3 i).users q.channel ≤ ((exactTable3 i).maskUpper : ℝ) ∧
      coordinateRisk (exactTable3 i).users q.channel ≤ ((exactTable3 i).maskUpper : ℝ) := by
  let r := exactTable3 i
  let g : ℝ := 6 / (r.columns : ℝ)
  have hn : 2 ≤ r.users := by fin_cases i <;> decide
  have hT : 0 < r.columns := by fin_cases i <;> decide
  have hh : 1 ≤ r.order := by fin_cases i <;> decide
  have hg : 0 < g := by unfold g; positivity
  have hfair (t : Fin r.columns) : g ≤ 1 - (1 / 7 : ℝ) := by
    fin_cases i <;> norm_num [g, r, exactTable3]
  have hcal : Calibrated q.channel (fun _ => g) := by
    apply (q.channel_calibrated_iff (fun _ => g)).2
    intro t
    constructor
    · exact hg
    · simpa only [MaskLaw.moment_singleton, Finset.card_singleton, pow_one] using
        hmom {t} (by simpa using hh)
  refine ⟨hPriv, hcal, ?_, exactTable3_mask_risk_of_gain i q hcal⟩
  let m := r.users - 1
  have hm : 0 < m := by omega
  have hnm : m + 1 = r.users := by omega
  have hBound := table3_leakage_bound_squared_of_energy (h := r.order) hm q (fun _ => g) hμ
    hfair hbox (fun I hI => by rw [hmom I hI, Finset.prod_const])
    (exactTable3_residualBound i) hC
  rw [hnm] at hBound
  have hD₀ : 0 ≤ Dfb q r.users := Dfb_nonneg q _
  exact (sq_le_sq₀ hD₀ (by positivity)).1 (hBound.trans (exactTable3_leakage_arithmetic i))

end Paper
