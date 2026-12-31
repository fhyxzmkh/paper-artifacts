import V8Math.ScreenRawFamily
import V8Math.ScreenRawPadding
import V8Math.ScreenTrimRisk
import V8Math.ScreenFiniteQuota

open MeasureTheory Set Real
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace V8.RealModel.ScreenReadPlan
noncomputable section

variable {N m : ℕ} (c : ScreenReadPlan N m)

def tallyAction (c : ScreenReadPlan N m) (O : ℕ) (u : PairScanTally) : ℝ :=
  clipLocation (if O<c.retained ∨ (u.side true).1≠c.retained ∨ (u.side false).1≠c.retained then 0
    else ((u.side true).2+(u.side false).2)/(2*(c.retained:ℝ)))

theorem tallyAction_meas :
    Measurable (fun p : ℕ × PairScanTally => c.tallyAction p.1 p.2) := by
  have hT := (PairScanTally.side_meas true).comp
    (measurable_snd : Measurable (Prod.snd : ℕ × PairScanTally → PairScanTally))
  have hF := (PairScanTally.side_meas false).comp
    (measurable_snd : Measurable (Prod.snd : ℕ × PairScanTally → PairScanTally))
  exact measurable_const.max ((Measurable.ite ((measurableSet_lt measurable_fst measurable_const).union
      ((measurableSet_eq_fun (measurable_fst.comp hT) measurable_const).compl.union
        (measurableSet_eq_fun (measurable_fst.comp hF) measurable_const).compl)) measurable_const
    (((measurable_snd.comp hT).add (measurable_snd.comp hF)).div_const _)).min measurable_const)

theorem tallyAction_range (O : ℕ) (u : PairScanTally) :
    c.tallyAction O u ∈ Icc (-1:ℝ) 1 := clipLocation_mem _

def paddedSequentialTally (α : ℝ) (h : 28 ≤ c.pairs+c.pairs)
    (w : c.RecordedScreen × (Fin (c.pairs+c.pairs-28) → Reports (c.correctionSize-1))) : PairScanTally :=
  let z := c.paddedScanData h w
  (c.rawScanConfig z.1.1 z.1.2).bothSides α (blockAt (fun _ => 0) z.2)

theorem paddedSequential_eq_action (α : ℝ) (h : 28 ≤ c.pairs+c.pairs)
    (w : c.RecordedScreen × (Fin (c.pairs+c.pairs-28) → Reports (c.correctionSize-1)))
    (hGood : w.1 ∉ c.recordedGateQuotaFailure α) :
    (c.screenedStrategy α).output w.1 =
      c.tallyAction (rawOpeningTally c.threshold (c.pairReports w.1.2)) (c.paddedSequentialTally α h w) := by
  have hQuota : c.openingCount (c.record w.1) ≤ m-c.pairs ∧
      (c.lowerFinal α w.1.1 (c.record w.1)).failed = false := by
    have he := not_or.mp hGood
    exact ⟨le_of_not_gt he.1,Bool.eq_false_of_not_eq_true he.2⟩
  let O := rawOpeningTally c.threshold (c.pairReports w.1.2)
  have hO : c.openingCount (c.record w.1) = O := c.record_openingCount_eq_tally w.1
  have hUpper : ¬ m-c.pairs < O := by rw [← hO]; exact not_lt.mpr hQuota.1
  by_cases hK : c.retained ≤ O
  · let raw := c.pairReports w.1.2
    let a := c.correctionBlocks w.1.2
    let b := padBlocks h (a,w.2)
    let u := c.rawRunSide α true w.1.1 raw a (.begin 0)
    let v := c.rawRunSide α false w.1.1 raw a (lowerStart u)
    have hRead : c.retained ≤ c.openingCount (c.record w.1) ∧
        c.openingCount (c.record w.1) ≤ m-c.pairs := ⟨hO ▸ hK,hQuota.1⟩
    have hv : v.failed = false := by
      have hQ := hQuota.2
      change (c.runSide α false w.1.1 (c.record w.1)
        (lowerStart (c.runSide α true w.1.1 (c.record w.1) (.begin 0)))).failed = false at hQ
      rw [c.record_runSide_eq_raw α true w.1 hRead,c.record_runSide_eq_raw α false w.1 hRead] at hQ
      exact hQ
    have hu : u.failed = false := by
      by_contra hn
      have hF : (lowerStart u).failed=true := Bool.eq_true_of_ne_false hn
      have hv' := scan_failed_mono (k:=c.retained) (O:=O)
        (b:=screenCorrectionBlocks c.pairs m O c.correctionSize) (r:=c.correctionSize) α
        (c.rawCappedBlockCount false a) (c.rawCandidate false raw)
        (fun j => c.scanCoin false j w.1.1) (lowerStart u) c.pairs hF
      change v.failed = true at hv'
      rw [hv] at hv'
      exact Bool.noConfusion hv'
    have hA : blockPrefix h b = a := blockPrefix_padBlocks h (a,w.2)
    have hU := c.rawRunSide_eq_unlimited α true w.1.1 raw h b (.begin 0) (hA.symm ▸ hu)
    have hV := c.rawRunSide_eq_unlimited α false w.1.1 raw h b (lowerStart u) (hA.symm ▸ hv)
    rw [hA] at hU hV
    let q := c.rawScanConfig w.1.1 raw
    let BB := blockAt (fun _ => 0) b
    let upper := scan q.retained q.opening (c.pairs+c.pairs) c.correctionSize α
      (fun i v => q.gateCount true (BB i) v) (q.candidate true) (q.coin true) (.begin 0) c.pairs
    let lower := scan q.retained q.opening (c.pairs+c.pairs) c.correctionSize α
      (fun i v => q.gateCount false (BB i) v) (q.candidate false) (q.coin false) (lowerStart upper) c.pairs
    have hU' : u = upper := hU
    have hV' : v = lower := by unfold lower; rw [← hU']; exact hV
    have hBoth : (q.bothSides α BB).toScanState false = lower ∧
        (q.bothSides α BB).side true = (upper.retained,upper.total) := q.bothSides_eq_scan α BB
    rw [← hV',← hU'] at hBoth
    rw [c.screenedStrategy_raw_output]
    change clipLocation (if O<c.retained ∨ m-c.pairs<O ∨ u.retained≠c.retained ∨
      v.retained≠c.retained ∨ v.failed=true then 0 else (u.total+v.total)/(2*(c.retained:ℝ))) = _
    have hTop : (c.paddedSequentialTally α h w).side true = (u.retained,u.total) := hBoth.2
    have hBot : (c.paddedSequentialTally α h w).side false = (v.retained,v.total) := by
      apply Prod.ext
      · exact congrArg ScanState.retained hBoth.1
      · exact congrArg ScanState.total hBoth.1
    simp [tallyAction,hTop,hBot,hUpper,hv]
    rfl
  · rw [c.screenedStrategy_raw_output]
    have hShort : O < c.retained := lt_of_not_ge hK
    simp [rawScreenReadout,tallyAction,show rawOpeningTally c.threshold (c.pairReports w.1.2)=O from rfl,hShort]

end
end V8.RealModel.ScreenReadPlan