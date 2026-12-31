import V8Math.ScreenCappedBudget
import V8Math.ScreenOpeningTable
import V8Math.ScreenQuotaMoment

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace V8.RealModel.ScreenReadPlan
noncomputable section

variable {N m : ℕ} (c : ScreenReadPlan N m)

abbrev RecordedScreen := c.screenSeed.space × Reports N

def recordedBlockFailures (w : c.RecordedScreen) : ℕ :=
  ScreenGrid.failuresBefore (23/25) (2*c.retained) (c.chronologicalCoins (23/25) (c.record w) w.1)

def recordedOverspend : Set c.RecordedScreen :=
  {w | m-c.pairs < c.openingCount (c.record w)+(c.correctionSize-1)*c.recordedBlockFailures w}

def recordedQuotaFailure : Set c.RecordedScreen :=
  {w | m-c.pairs < c.openingCount (c.record w) ∨ (c.lowerFinal (23/25) w.1 (c.record w)).failed = true}

open private ScanMeasured openingCount_meas runSide_measured from V8Math.ScreenScanDecode

private theorem recordedAnswers_meas :
    Measurable (fun w : c.RecordedScreen => c.record w) :=
  ((c.program c.screenSeed.space).linearPolicy 2).record_meas

theorem recordedBlockFailures_meas : Measurable c.recordedBlockFailures := by
  have harg : Measurable (fun w : c.RecordedScreen => (w.1,c.record w)) :=
    measurable_fst.prodMk c.recordedAnswers_meas
  have hcoins := (c.chronologicalCoins_meas (23/25)).comp harg
  have h := (ScreenGrid.failuresBefore_meas (23/25) (c.pairs+c.pairs) (2*c.retained)).comp hcoins
  exact h

theorem recordedOverspend_meas : MeasurableSet c.recordedOverspend := by
  have ho := (openingCount_meas c).comp c.recordedAnswers_meas
  exact measurableSet_lt measurable_const (ho.add (measurable_const.mul c.recordedBlockFailures_meas))

theorem recordedQuotaFailure_meas : MeasurableSet c.recordedQuotaFailure := by
  have hs : Measurable (Prod.fst : c.RecordedScreen → c.screenSeed.space) := measurable_fst
  have hstart : ScanMeasured (fun _ : c.RecordedScreen => ScanState.begin 0) :=
    ⟨measurable_const,measurable_const,measurable_const,measurable_const⟩
  have hu := runSide_measured c (23/25) true hs c.recordedAnswers_meas hstart
  have hl : ScanMeasured (fun w : c.RecordedScreen => lowerStart (c.upperFinal (23/25) w.1 (c.record w))) :=
    ⟨hu.1,measurable_const,measurable_const,hu.2.2.2⟩
  have hv := runSide_measured c (23/25) false hs c.recordedAnswers_meas hl
  have ho := (openingCount_meas c).comp c.recordedAnswers_meas
  exact (measurableSet_lt measurable_const ho).union (measurableSet_eq_fun hv.2.2.2 measurable_const)

theorem recordedBlockFailures_probability (P : Measure ℝ) [IsProbabilityMeasure P]
    (hk : c.retained ≤ 28) (hl : 2*c.retained+28 ≤ c.pairs+c.pairs) :
    (c.screenSeed.law.prod (copies P N)).real {w | 28 < c.recordedBlockFailures w} < (1:ℝ)/10^10 := by
  have he : {w : c.RecordedScreen | 28 < c.recordedBlockFailures w} =
      {w : c.RecordedScreen | Ranks.below (fun j : Fin (2*c.retained+28) =>
        c.chronologicalCoins (23/25) (c.record w) w.1 (Fin.castLEEmb hl j)) (23/25) < 2*c.retained} := by
    ext w
    change 28 < c.recordedBlockFailures w ↔ _
    rw [recordedBlockFailures,failuresBefore_gt_iff_shortage _ _ hl,
      coinPrefixCount_eq_below _ _ hl]
    rfl
  rw [he]
  exact c.recordedChronologicalCoins_shortBlock P hk hl

theorem recordedOverspend_bound (P : Measure ℝ) [IsProbabilityMeasure P]
    {p t : ℝ} (ht : 1 ≤ t) (hp : WorstOpening.openingProbability c.threshold P ≤ p)
    (hd : 0 < 25-2*t^(c.correctionSize-1)) :
    (c.screenSeed.law.prod (copies P N)).real c.recordedOverspend ≤
      (1-p+p*t)^c.pairs/t^(m-c.pairs)*((23:ℝ)/(25-2*t^(c.correctionSize-1)))^(2*c.retained) := by
  let A := Fin c.pairs → ℝ × ℝ
  let B := Reports (c.pairs+c.pairs)
  let f : c.RecordedScreen → A × B := fun w =>
    (c.pairReports w.2,c.chronologicalCoins (23/25) (c.record w) w.1)
  let E : Set (A × B) := {x | m-c.pairs < ScreenGrid.openingTally c.threshold x.1+
    (c.correctionSize-1)*ScreenGrid.failuresBefore (23/25) (2*c.retained) x.2}
  have hf₀ := ((c.pairReports_law P).prod
    (MeasurePreserving.id (uniformSample (c.pairs+c.pairs)))).comp
      (c.recordedChronologicalCoins_law (23/25) P)
  have hf : MeasurePreserving f (c.screenSeed.law.prod (copies P N))
      ((c.pairReportLaw P).prod (uniformSample (c.pairs+c.pairs))) := hf₀
  have hOpen := (ScreenGrid.openingTally_meas c.pairs c.threshold).comp
    (measurable_fst : Measurable (Prod.fst : A × B → A))
  have hFail := (ScreenGrid.failuresBefore_meas (23/25) (c.pairs+c.pairs) (2*c.retained)).comp
    (measurable_snd : Measurable (Prod.snd : A × B → B))
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (hOpen.add (measurable_const.mul hFail))
  have he : c.recordedOverspend = f ⁻¹' E := by
    ext w
    change m-c.pairs < c.openingCount (c.record w)+(c.correctionSize-1)*c.recordedBlockFailures w ↔
      m-c.pairs < ScreenGrid.openingTally c.threshold (c.pairReports w.2)+
        (c.correctionSize-1)*c.recordedBlockFailures w
    rw [c.record_openingCount_eq_tally w]
    simp only [rawOpeningTally,ScreenGrid.openingTally,WorstOpening.mem_openEvent]
  rw [he]
  have hPres := hf.measureReal_preimage hE.nullMeasurableSet
  rw [hPres]
  exact ScreenGrid.opening_budget_probability (n := c.pairs) (m := m)
    (l := c.pairs+c.pairs) (k := c.retained) (r := c.correctionSize) ht hp hd

private theorem paper_quota_dimensions :
    ∀ r ∈ bandPanelA ++ bandPanelB, 1 < r.correctionSize ∧ r.retained ≤ 28 ∧
      2*r.retained+28 ≤ (r.pairThousands*1000)+(r.pairThousands*1000) := by
  have h : (bandPanelA ++ bandPanelB).all (fun r => decide (1 < r.correctionSize ∧ r.retained ≤ 28 ∧
      2*r.retained+28 ≤ (r.pairThousands*1000)+(r.pairThousands*1000))) = true := by decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using h

theorem paper_recorded_quota_failure {r : BandTableRow} (hrow : r ∈ bandPanelA ++ bandPanelB)
    (hn : c.pairs = r.pairThousands*1000) (hm : m = r.queries) (hk : c.retained = r.retained)
    (hr : c.correctionSize = r.correctionSize) (hc : c.threshold = (r.thresholdHundredths:ℝ)/100)
    {μ ε : ℝ} (he : ε ≤ 1/2) {P : Measure ℝ} (hp : InBand μ ε P) :
    (c.screenSeed.law.prod (copies P N)).real c.recordedQuotaFailure <
      (1:ℝ)/10^10+1/50000000 := by
  let A := {w : c.RecordedScreen | 28 < c.recordedBlockFailures w}
  have : IsProbabilityMeasure P := hp.1
  obtain ⟨hr',hk',hl⟩ := paper_quota_dimensions r hrow
  have hSub : c.recordedQuotaFailure ⊆ A ∪ c.recordedOverspend := by
    intro w hw
    exact c.capped_failure_covered (23/25) (c.record w) w.1 (by simpa only [hr] using hr') hw
  have hs : (c.screenSeed.law.prod (copies P N)).real A < (1:ℝ)/10^10 :=
    c.recordedBlockFailures_probability P (by simpa only [hk] using hk') (by simpa only [hk,hn] using hl)
  have hCheck : ScreenGrid.quotaCheck (r.pairThousands*1000) r.queries r.retained
      r.correctionSize r.openingHundredThousandths r.profileStep := by
    rcases List.mem_append.mp hrow with h|h
    · exact ScreenGrid.quota_panel_A_checks r h
    · exact ScreenGrid.quota_panel_B_checks r h
  let t : ℝ := 1+(r.profileStep:ℝ)/10000
  have ht : 1 ≤ t := by
    change 1 ≤ 1+(r.profileStep:ℝ)/10000
    have h : 0 ≤ (r.profileStep:ℝ)/10000 := by positivity
    linarith only [h]
  have hden : 0 < 25-2*t^(c.correctionSize-1) := by
    rw [hr]
    exact (ScreenGrid.quotaCheck_sound hCheck).1
  have hpo : WorstOpening.openingProbability c.threshold P ≤ (r.openingHundredThousandths:ℝ)/100000 := by
    rw [hc]
    exact (ScreenGrid.paper_opening_probability hrow he hp).le
  have hBudget := c.recordedOverspend_bound P ht hpo hden
  have hNum : (1-(r.openingHundredThousandths:ℝ)/100000+
      ((r.openingHundredThousandths:ℝ)/100000)*t)^c.pairs/t^(m-c.pairs)*
      ((23:ℝ)/(25-2*t^(c.correctionSize-1)))^(2*c.retained) < (1:ℝ)/50000000 := by
    simpa only [ScreenGrid.quotaExpression,hn,hm,hk,hr,t] using (ScreenGrid.quotaCheck_sound hCheck).2
  have hm' : (c.screenSeed.law.prod (copies P N)).real c.recordedOverspend < (1:ℝ)/50000000 :=
    hBudget.trans_lt hNum
  refine (measureReal_mono hSub).trans_lt ?_
  exact (measureReal_union_le A c.recordedOverspend).trans_lt (add_lt_add hs hm')

end
end V8.RealModel.ScreenReadPlan
