import V8Math.ScreenUncappedScan
import V8Math.ScreenScanRequestMeas
import V8Math.ScreenRawOutput

open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel.ScreenReadPlan
noncomputable section

theorem rawCorrectionCount_meas (upper : Bool) (r : ℕ) (c v : ℝ) :
    Measurable (fun q : Reports r => rawCorrectionCount upper q c v) := by
  unfold rawCorrectionCount
  apply Finset.measurable_sum
  intro j _
  cases upper
  · simp only [Bool.false_eq_true,ite_false]
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j))
      measurable_const measurable_const
  · simp only [ite_true]
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply j) measurable_const)
      measurable_const measurable_const

theorem PairScanTally.side_meas (upper : Bool) :
    Measurable (fun u : PairScanTally => u.side upper) := by
  cases upper
  · exact measurable_snd.comp measurable_snd
  · exact measurable_fst.comp measurable_snd

theorem PairScanTally.keep_meas (upper : Bool) (x : ℝ) :
    Measurable (fun u : PairScanTally => u.keep upper x) := by
  have mK := ((measurable_fst.comp (PairScanTally.side_meas upper)).add_const 1).prodMk
    ((measurable_snd.comp (PairScanTally.side_meas upper)).add_const x)
  cases upper
  · exact measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk mK)
  · exact measurable_fst.prodMk (mK.prodMk (measurable_snd.comp measurable_snd))

theorem PairScanTally.consume_meas : Measurable (PairScanTally.consume : PairScanTally → PairScanTally) :=
  (measurable_fst.add_const 1).prodMk measurable_snd

variable {n r : ℕ} (c : UncappedScan n r)

theorem UncappedScan.active_measSet (i : Fin (n+n)) :
    MeasurableSet {u | c.active i u} := by
  by_cases h : slotRank i < c.opening
  · simpa only [UncappedScan.active,h,true_and,Function.comp_apply] using
      (measurableSet_lt (measurable_fst.comp (PairScanTally.side_meas (slotUpper i))) measurable_const)
  · simp [UncappedScan.active,h]

theorem UncappedScan.needs_meas (α : ℝ) (i : Fin (n+n)) :
    Measurable ((c.request α).needs i) := by
  have hSet : MeasurableSet {u | c.active i u ∧ α ≤ c.slotCoin i} := by
    by_cases h : α ≤ c.slotCoin i
    · simpa only [h,and_true] using c.active_measSet i
    · simp [h]
  have he : (c.request α).needs i =
      (fun x => if c.active i x ∧ α ≤ c.slotCoin i then true else false) := by
    funext x
    change decide (c.active i x ∧ α ≤ c.slotCoin i) = _
    split_ifs with h
    · exact decide_eq_true h
    · exact decide_eq_false h
  rw [he]
  exact Measurable.ite hSet measurable_const measurable_const

theorem UncappedScan.skip_meas (α : ℝ) (i : Fin (n+n)) :
    Measurable ((c.request α).skip i) :=
  Measurable.ite (c.active_measSet i) (PairScanTally.keep_meas _ _) measurable_id

theorem UncappedScan.read_meas (α : ℝ) (i : Fin (n+n))
    (hC : Measurable (fun q => c.gateCount (slotUpper i) q (c.slotCandidate i))) :
    Measurable (fun p : PairScanTally × Reports (r-1) => (c.request α).read i p.1 p.2) := by
  have hG : Measurable (fun z => screenGate r α (c.gateCount (slotUpper i) z (c.slotCandidate i))) :=
    (measurable_of_countable (screenGate r α)).comp hC
  exact Measurable.ite (measurableSet_lt measurable_const (hG.comp measurable_snd))
    (((PairScanTally.keep_meas _ _).comp PairScanTally.consume_meas).comp measurable_fst)
    (PairScanTally.consume_meas.comp measurable_fst)

theorem UncappedScan.correction_packing_law (α : ℝ) (P : Measure ℝ) [IsProbabilityMeasure P]
    (s : PairScanTally) (future : List (Fin (n+n))) (hf : future.Nodup)
    (hC : ∀ side x, Measurable (fun b : Reports (r-1) => c.gateCount side b x)) :
    (Measure.pi (fun _ : Fin (n+n) => copies P (r-1))).map (fun a => (c.request α).labelled a future s) =
      (Measure.pi (fun _ : Fin (n+n) => copies P (r-1))).map ((c.request α).sequential future s) :=
  (c.request α).labelled_sequential_simulation future hf s (copies P (r-1))
    (c.needs_meas α) (c.skip_meas α) (fun i => c.read_meas α i (hC _ _))

end
end V8.RealModel.ScreenReadPlan