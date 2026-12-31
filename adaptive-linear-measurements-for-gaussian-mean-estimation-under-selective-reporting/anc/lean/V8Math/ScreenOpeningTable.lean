import V8Math.ScreenOpeningC200
import V8Math.BandPanelTable

open Real Set MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

namespace V8.RealModel.ScreenGrid
noncomputable section

private theorem opening_check_135 : OpeningBoxCheck 135 45410 := by
  unfold OpeningBoxCheck
  decide +kernel

private theorem opening_check_160 : OpeningBoxCheck 160 37850 := by
  unfold OpeningBoxCheck
  decide +kernel

private theorem opening_check_180 : OpeningBoxCheck 180 31874 := by
  unfold OpeningBoxCheck
  decide +kernel

private theorem opening_check_185 : OpeningBoxCheck 185 30423 := by
  unfold OpeningBoxCheck
  decide +kernel

private theorem opening_check_190 : OpeningBoxCheck 190 28994 := by
  unfold OpeningBoxCheck
  decide +kernel

private theorem opening_check_195 : OpeningBoxCheck 195 27592 := by
  unfold OpeningBoxCheck
  decide +kernel

private theorem opening_check_205 : OpeningBoxCheck 205 24875 := by
  unfold OpeningBoxCheck
  decide +kernel

private theorem opening_check_210 : OpeningBoxCheck 210 23565 := by
  unfold OpeningBoxCheck
  decide +kernel

private theorem opening_check_215 : OpeningBoxCheck 215 22291 := by
  unfold OpeningBoxCheck
  decide +kernel

private theorem opening_check_220 : OpeningBoxCheck 220 21055 := by
  unfold OpeningBoxCheck
  decide +kernel

private def tableOpeningWidths : List (ℕ × ℕ) :=
  [(180,31874),(185,30423),(190,28994),(195,27592),(200,26218),(205,24875),(210,23565),(215,22291),(220,21055)]

private theorem tableOpeningWidths_check {C P : ℕ} (h : (C,P) ∈ tableOpeningWidths) :
    OpeningBoxCheck C P := by
  simp only [tableOpeningWidths,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact opening_check_180
  · exact opening_check_185
  · exact opening_check_190
  · exact opening_check_195
  · exact opening_check_200
  · exact opening_check_205
  · exact opening_check_210
  · exact opening_check_215
  · exact opening_check_220

private theorem paper_opening_widths :
    ∀ r ∈ bandPanelA ++ bandPanelB, 135 ≤ r.thresholdHundredths ∧
      (r.thresholdHundredths,r.openingHundredThousandths) ∈ tableOpeningWidths := by
  have h : (bandPanelA ++ bandPanelB).all (fun r ↦ decide (135 ≤ r.thresholdHundredths ∧
      (r.thresholdHundredths,r.openingHundredThousandths) ∈ tableOpeningWidths)) = true := by decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using h

theorem paper_opening_probability {r : BandTableRow} (hr : r ∈ bandPanelA ++ bandPanelB)
    {μ ε : ℝ} (he : ε ≤ 1/2) {p : Measure ℝ} (hp : InBand μ ε p) :
    WorstOpening.openingProbability ((r.thresholdHundredths:ℝ)/100) p <
      (r.openingHundredThousandths:ℝ)/100000 := by
  obtain ⟨hc,hm⟩ := paper_opening_widths r hr
  exact openingBoxCheck_sound hc (tableOpeningWidths_check hm) he hp

theorem opening_reference_bounds {μ ε : ℝ} (he : ε ≤ 1/2) {p : Measure ℝ} (hp : InBand μ ε p) :
    WorstOpening.openingProbability 1.35 p < 0.4541 ∧
    WorstOpening.openingProbability 1.6 p < 0.3785 ∧
    WorstOpening.openingProbability 1.8 p < 0.3189 ∧
    WorstOpening.openingProbability 2.2 p < 0.2108 := by
  have h135 := openingBoxCheck_sound (le_refl 135) opening_check_135 he hp
  have h160 := openingBoxCheck_sound (by decide) opening_check_160 he hp
  have h180 := openingBoxCheck_sound (by decide) opening_check_180 he hp
  have h220 := openingBoxCheck_sound (by decide) opening_check_220 he hp
  exact ⟨by norm_num at h135 ⊢; exact h135,
    by norm_num at h160 ⊢; exact h160,
    by norm_num at h180 ⊢; linarith only [h180],
    by norm_num at h220 ⊢; linarith only [h220]⟩

end
end V8.RealModel.ScreenGrid
