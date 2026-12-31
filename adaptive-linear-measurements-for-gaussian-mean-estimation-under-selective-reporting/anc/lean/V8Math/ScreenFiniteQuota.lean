import V8Math.ScreenFiniteQuotaNumeric

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace V8.RealModel
noncomputable section
namespace ScreenReadPlan

open private chance_short_eq_sum from V8Math.ScreenCoinChronology
open private recordedAnswers_meas from V8Math.ScreenRecordedQuota
open private ScanMeasured openingCount_meas runSide_measured from V8Math.ScreenScanDecode

variable {N m : ℕ} (c : ScreenReadPlan N m)

def recordedGateFailures (α : ℝ) (w : c.RecordedScreen) : ℕ :=
  ScreenGrid.failuresBefore α (2*c.retained) (c.chronologicalCoins α (c.record w) w.1)

def recordedGateOverspend (α : ℝ) : Set c.RecordedScreen :=
  {w | m-c.pairs < c.openingCount (c.record w)+(c.correctionSize-1)*c.recordedGateFailures α w}

def recordedGateQuotaFailure (α : ℝ) : Set c.RecordedScreen :=
  {w | m-c.pairs < c.openingCount (c.record w) ∨ (c.lowerFinal α w.1 (c.record w)).failed = true}

theorem recordedGateQuotaFailure_meas (α : ℝ) : MeasurableSet (c.recordedGateQuotaFailure α) := by
  have hs : Measurable (Prod.fst : c.RecordedScreen → c.screenSeed.space) := measurable_fst
  have hstart : ScanMeasured (fun _ : c.RecordedScreen => ScanState.begin 0) :=
    ⟨measurable_const,measurable_const,measurable_const,measurable_const⟩
  have hu := runSide_measured c α true hs (recordedAnswers_meas c) hstart
  have hl : ScanMeasured (fun w : c.RecordedScreen => lowerStart (c.upperFinal α w.1 (c.record w))) :=
    ⟨hu.1,measurable_const,measurable_const,hu.2.2.2⟩
  have hv := runSide_measured c α false hs (recordedAnswers_meas c) hl
  have ho := (openingCount_meas c).comp (recordedAnswers_meas c)
  exact (measurableSet_lt measurable_const ho).union (measurableSet_eq_fun hv.2.2.2 measurable_const)

theorem recordedGateFailures_chance (α : ℝ) (P : Measure ℝ) [IsProbabilityMeasure P]
    {cap : ℕ} (hl : 2*c.retained+cap ≤ c.pairs+c.pairs) :
    (c.screenSeed.law.prod (copies P N)).real {w | cap < c.recordedGateFailures α w} =
      Ranks.chance (2*c.retained+cap) (Iio (2*c.retained)) α := by
  have he : {w : c.RecordedScreen | cap < c.recordedGateFailures α w} =
      {w : c.RecordedScreen | Ranks.below (fun j : Fin (2*c.retained+cap) =>
        c.chronologicalCoins α (c.record w) w.1 (Fin.castLEEmb hl j)) α ∈ Iio (2*c.retained)} := by
    ext w
    change cap < c.recordedGateFailures α w ↔ _
    rw [recordedGateFailures,failuresBefore_gt_iff_shortage _ _ hl,coinPrefixCount_eq_below _ _ hl]
    rfl
  rw [he]
  exact c.recordedChronologicalCoins_count α P hl (Iio (2*c.retained))

theorem recordedGateOverspend_bound (P : Measure ℝ) [IsProbabilityMeasure P]
    {p t α : ℝ} (ht : 1 ≤ t) (hα : α ∈ Icc 0 1)
    (hp : WorstOpening.openingProbability c.threshold P ≤ p)
    (hd : 0 < 1-(1-α)*t^(c.correctionSize-1)) :
    (c.screenSeed.law.prod (copies P N)).real (c.recordedGateOverspend α) ≤
      (1-p+p*t)^c.pairs/t^(m-c.pairs)*(α/(1-(1-α)*t^(c.correctionSize-1)))^(2*c.retained) := by
  let A := Fin c.pairs → ℝ × ℝ
  let B := Reports (c.pairs+c.pairs)
  let f : c.RecordedScreen → A × B := fun w =>
    (c.pairReports w.2,c.chronologicalCoins α (c.record w) w.1)
  let E : Set (A × B) := {x | m-c.pairs < ScreenGrid.openingTally c.threshold x.1+
    (c.correctionSize-1)*ScreenGrid.failuresBefore α (2*c.retained) x.2}
  have hf₀ := ((c.pairReports_law P).prod
    (MeasurePreserving.id (uniformSample (c.pairs+c.pairs)))).comp
      (c.recordedChronologicalCoins_law α P)
  have hf : MeasurePreserving f (c.screenSeed.law.prod (copies P N))
      ((c.pairReportLaw P).prod (uniformSample (c.pairs+c.pairs))) := hf₀
  have hOpen := (ScreenGrid.openingTally_meas c.pairs c.threshold).comp
    (measurable_fst : Measurable (Prod.fst : A × B → A))
  have hFail := (ScreenGrid.failuresBefore_meas α (c.pairs+c.pairs) (2*c.retained)).comp
    (measurable_snd : Measurable (Prod.snd : A × B → B))
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (hOpen.add (measurable_const.mul hFail))
  have he : c.recordedGateOverspend α = f ⁻¹' E := by
    ext w
    change m-c.pairs < c.openingCount (c.record w)+(c.correctionSize-1)*c.recordedGateFailures α w ↔
      m-c.pairs < ScreenGrid.openingTally c.threshold (c.pairReports w.2)+
        (c.correctionSize-1)*c.recordedGateFailures α w
    rw [c.record_openingCount_eq_tally w]
    simp only [rawOpeningTally,ScreenGrid.openingTally,WorstOpening.mem_openEvent]
  have hPres := hf.measureReal_preimage hE.nullMeasurableSet
  rw [he,hPres]
  exact ScreenGrid.opening_budget_probability_of_gate (n := c.pairs) (m := m)
    (l := c.pairs+c.pairs) (k := c.retained) (r := c.correctionSize) ht hα hp hd

theorem recordedGateQuotaFailure_subset (α : ℝ) (hr : 1 < c.correctionSize) :
    c.recordedGateQuotaFailure α ⊆ {w | 28 < c.recordedGateFailures α w} ∪ c.recordedGateOverspend α :=
  fun w hw => c.capped_failure_covered α (c.record w) w.1 hr hw

end ScreenReadPlan

namespace FiniteScreenRow

open private chance_short_eq_sum from V8Math.ScreenCoinChronology

/-- At each appendix sample threshold, the actual screen satisfies both strict quota bounds. -/
theorem quota_probabilities (r : FiniteScreenRow) (hr : r ∈ finiteScreenRows)
    {N : ℕ} (hN : r.reports ≤ N) {μ ε : ℝ} (he : ε ≤ 1/2)
    {P : Measure ℝ} (hp : InBand μ ε P) :
    let c := r.readPlan hr hN
    let z := c.screenSeed.law.prod (copies P N)
    z.real {w | 28 < c.recordedGateFailures r.alpha w} < (1:ℝ)/10^10 ∧
      z.real (c.recordedGateOverspend r.alpha) < (1:ℝ)/50000000 ∧
      z.real (c.recordedGateQuotaFailure r.alpha) < (1:ℝ)/10^10+1/50000000 := by
  let c := r.readPlan hr hN
  let z := c.screenSeed.law.prod (copies P N)
  have : IsProbabilityMeasure P := hp.1
  obtain ⟨_,_,hr',ha',_,hl⟩ := geometry hr
  have ha : r.alpha ∈ Icc (0:ℝ) 1 := by
    unfold alpha
    exact ⟨by positivity,(div_le_one (by norm_num)).2 (by exact_mod_cast ha')⟩
  have ht : 1 ≤ r.tilt := by
    unfold tilt
    have h : 0 ≤ (r.tiltTenThousandths:ℝ)/10000 := by positivity
    linarith only [h]
  have hs : z.real {w | 28 < c.recordedGateFailures r.alpha w} < (1:ℝ)/10^10 := by
    have hw := c.recordedGateFailures_chance r.alpha P (cap := 28) hl
    change (c.screenSeed.law.prod (copies P N)).real {w | 28 < c.recordedGateFailures r.alpha w} < _
    rw [hw,chance_short_eq_sum ha]
    exact short_probability hr
  have hBudget := c.recordedGateOverspend_bound P ht ha (opening_probability hr he hp).le
    (quota_denominator_and_bound hr).1
  have hb : z.real (c.recordedGateOverspend r.alpha) < (1:ℝ)/50000000 :=
    hBudget.trans_lt (quota_denominator_and_bound hr).2
  refine ⟨hs,hb,?_⟩
  have hsub := c.recordedGateQuotaFailure_subset r.alpha hr'
  have hmono := measureReal_mono (μ := z) hsub
  have hsum := measureReal_union_le (μ := z)
    {w | 28 < c.recordedGateFailures r.alpha w} (c.recordedGateOverspend r.alpha)
  exact (hmono.trans hsum).trans_lt (add_lt_add hs hb)

end FiniteScreenRow
end
end V8.RealModel
