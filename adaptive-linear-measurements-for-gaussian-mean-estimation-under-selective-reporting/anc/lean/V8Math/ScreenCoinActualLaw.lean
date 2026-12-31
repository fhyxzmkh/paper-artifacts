import V8Math.ScreenCoinChronology
import V8Math.ScreenReplaySeedLaw

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace V8.RealModel.ScreenReadPlan
noncomputable section

open private chance_short_eq_sum from V8Math.ScreenCoinChronology

variable {N m : ℕ} (c : ScreenReadPlan N m)

/-- Chronological coins of the actual recorded screen are independent of all raw reports. -/
theorem recordedChronologicalCoins_law (α : ℝ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    MeasurePreserving
      (fun w : c.screenSeed.space × Reports N => (w.2,c.chronologicalCoins α (c.record w) w.1))
      (c.screenSeed.law.prod (copies P N)) ((copies P N).prod (uniformSample (c.pairs+c.pairs))) := by
  let z : c.screenSeed.space := fun _ => 0
  let f := fun x : Reports N => c.record (z,x)
  have hg : Measurable (fun x : Reports N => (z,x)) := measurable_const.prodMk measurable_id
  have hf₀ := ((c.program c.screenSeed.space).linearPolicy 2).record_meas.comp hg
  have hf : Measurable f := hf₀
  have h := (c.chronologicalCoins_joint_law (copies P N) α hf).comp
    (Measure.measurePreserving_swap (μ := c.screenSeed.law) (ν := copies P N))
  have hEq : (fun w : c.screenSeed.space × Reports N =>
      (w.2,c.chronologicalCoins α (f w.2) w.1)) =
      (fun w : c.screenSeed.space × Reports N => (w.2,c.chronologicalCoins α (c.record w) w.1)) := by
    funext w
    have he : f w.2 = c.record w := c.record_seed_eq z w.1 w.2
    rw [he]
  rw [← hEq]
  exact h

theorem recordedChronologicalCoins_count (α : ℝ) (P : Measure ℝ) [IsProbabilityMeasure P]
    {L : ℕ} (hL : L ≤ c.pairs+c.pairs) (A : Set ℕ) :
    (c.screenSeed.law.prod (copies P N)).real
      {w | Ranks.below (fun j : Fin L => c.chronologicalCoins α (c.record w) w.1
        (Fin.castLEEmb hL j)) α ∈ A} = Ranks.chance L A α := by
  have hl := (TreeSearchParameters.restrict_coordinate_law
    (fun _ : Fin (c.pairs+c.pairs) => uniformCoin) (Fin.castLEEmb hL)).comp
      (measurePreserving_snd.comp (c.recordedChronologicalCoins_law α P))
  have hp := hl.measureReal_preimage (Ranks.event_meas L A α).nullMeasurableSet
  exact hp

theorem recordedChronologicalCoins_shortBlock (P : Measure ℝ) [IsProbabilityMeasure P]
    (hk : c.retained ≤ 28) (hL : 2*c.retained+28 ≤ c.pairs+c.pairs) :
    (c.screenSeed.law.prod (copies P N)).real
      {w | Ranks.below (fun j : Fin (2*c.retained+28) =>
        c.chronologicalCoins (23/25) (c.record w) w.1 (Fin.castLEEmb hL j)) (23/25) <
          2*c.retained} < (1:ℝ)/10^10 := by
  change (c.screenSeed.law.prod (copies P N)).real
    {w | Ranks.below (fun j : Fin (2*c.retained+28) =>
      c.chronologicalCoins (23/25) (c.record w) w.1 (Fin.castLEEmb hL j)) (23/25) ∈
      Iio (2*c.retained)} < _
  rw [c.recordedChronologicalCoins_count (23/25) P hL,
    chance_short_eq_sum (by norm_num : (23/25:ℝ) ∈ Icc 0 1)]
  exact ScreenGrid.shortBlock_probability hk

private theorem paper_coin_dimensions :
    ∀ r ∈ bandPanelA ++ bandPanelB, r.retained ≤ 28 ∧
      2*r.retained+28 ≤ (1000*r.pairThousands)+(1000*r.pairThousands) := by
  have h : (bandPanelA ++ bandPanelB).all (fun r => decide (r.retained ≤ 28 ∧
      2*r.retained+28 ≤ (1000*r.pairThousands)+(1000*r.pairThousands))) = true := by decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using h

theorem paper_recordedChronologicalCoins_shortBlock (P : Measure ℝ) [IsProbabilityMeasure P]
    {r : BandTableRow} (hr : r ∈ bandPanelA ++ bandPanelB) (hk : c.retained = r.retained)
    (hn : c.pairs = 1000*r.pairThousands) :
    ∃ (hL : 2*c.retained+28 ≤ c.pairs+c.pairs),
      (c.screenSeed.law.prod (copies P N)).real
        {w | Ranks.below (fun j : Fin (2*c.retained+28) =>
          c.chronologicalCoins (23/25) (c.record w) w.1 (Fin.castLEEmb hL j)) (23/25) <
            2*c.retained} < (1:ℝ)/10^10 := by
  obtain ⟨hretained,hn'⟩ := paper_coin_dimensions r hr
  have hret : c.retained ≤ 28 := hk.symm ▸ hretained
  have hL : 2*c.retained+28 ≤ c.pairs+c.pairs := by simpa only [hk,hn] using hn'
  exact ⟨hL,c.recordedChronologicalCoins_shortBlock P hret hL⟩

end
end V8.RealModel.ScreenReadPlan
