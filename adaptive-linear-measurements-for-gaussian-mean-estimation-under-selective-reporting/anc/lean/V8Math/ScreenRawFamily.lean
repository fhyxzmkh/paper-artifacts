import V8Math.ScreenRawUnlimited
import V8Math.ScreenRawLabels
import V8Math.ScreenScanFamily
import V8Math.ScreenQuotaMoment

open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace V8.RealModel.ScreenReadPlan
noncomputable section

variable {N m : ℕ} (c : ScreenReadPlan N m)

theorem rawOpeningTally_eq_openingTally (z : Fin c.pairs → ℝ × ℝ) :
    rawOpeningTally c.threshold z = ScreenGrid.openingTally c.threshold z := by
  unfold rawOpeningTally ScreenGrid.openingTally
  apply Finset.sum_congr rfl
  intro i _
  simp only [WorstOpening.mem_openEvent]

theorem rawCandidate_meas (upper : Bool) (j : ℕ) :
    Measurable (fun z : Fin c.pairs → ℝ × ℝ => c.rawCandidate upper z j) := by
  by_cases hj : j < c.pairs
  · have hOrder := (Ranks.order_meas (⟨j,hj⟩ : Fin c.pairs)).comp
        (Measurable.of_eval (c.rawSortKey_meas upper))
    cases upper
    · simpa only [rawCandidate,dite_eq_left hj,Bool.false_eq_true,ite_false,Function.comp_def] using hOrder
    · simpa only [rawCandidate,dite_eq_left hj,ite_true,Function.comp_def] using (measurable_neg.comp hOrder)
  · simpa only [rawCandidate,dite_eq_right hj] using
      (measurable_const (a:=0) : Measurable (fun _ : Fin c.pairs → ℝ × ℝ => (0:ℝ)))

theorem scanCoin_raw_meas (upper : Bool) (j : ℕ) :
    Measurable (fun s : c.screenSeed.space => c.scanCoin upper j s) := by
  by_cases hj : j < c.pairs
  · simp only [scanCoin,dite_eq_left hj]
    exact measurable_pi_apply _
  · simp [scanCoin,hj]

theorem rawCorrection_joint_meas (upper : Bool) (r : ℕ) (threshold : ℝ) :
    Measurable (fun w : Reports r × ℝ => rawCorrectionCount upper w.1 threshold w.2) := by
  unfold rawCorrectionCount
  apply Finset.measurable_sum
  intro i _
  have hX : Measurable (fun w : Reports r × ℝ => w.1 i) := (measurable_pi_apply i).comp measurable_fst
  cases upper
  · simp only [Bool.false_eq_true,ite_false]
    exact Measurable.ite (measurableSet_lt (measurable_snd.add_const _) hX)
      measurable_const measurable_const
  · simp only [ite_true]
    exact Measurable.ite (measurableSet_lt hX (measurable_snd.sub_const _))
      measurable_const measurable_const

abbrev RawScanData := c.screenSeed.space × (Fin c.pairs → ℝ × ℝ)

theorem rawScanFamily (α : ℝ) :
    ScanRequest.MeasurableFamily (fun w : c.RawScanData => (c.rawScanConfig w.1 w.2).request α) := by
  let X := c.RawScanData
  let B := Reports (c.correctionSize-1)
  let cfg (w : X) := c.rawScanConfig w.1 w.2
  have mCandidate (i : Fin (c.pairs+c.pairs)) : Measurable (fun w : X => (cfg w).slotCandidate i) :=
    (c.rawCandidate_meas (slotUpper i) (slotRank i)).comp measurable_snd
  have mCoin (i : Fin (c.pairs+c.pairs)) : Measurable (fun w : X => (cfg w).slotCoin i) :=
    (c.scanCoin_raw_meas (slotUpper i) (slotRank i)).comp measurable_fst
  have mOpening : Measurable (fun w : X => (cfg w).opening) :=
    (rawOpeningTally_meas c.threshold).comp measurable_snd
  have mActive (i : Fin (c.pairs+c.pairs)) : MeasurableSet {w : X × PairScanTally |
      (cfg w.1).active i w.2} :=
    (measurableSet_lt measurable_const (mOpening.comp measurable_fst)).inter
      (measurableSet_lt ((measurable_fst.comp (PairScanTally.side_meas (slotUpper i))).comp measurable_snd)
        measurable_const)
  have mKeepSide (b : Bool) (i : Fin (c.pairs+c.pairs)) :
      Measurable (fun w : X × PairScanTally => w.2.keep b ((cfg w.1).slotCandidate i)) := by
    let ux := ((measurable_fst.comp (PairScanTally.side_meas b)).comp
      (measurable_snd : Measurable (Prod.snd : X × PairScanTally → PairScanTally))).add_const 1
    let uy := ((measurable_snd.comp (PairScanTally.side_meas b)).comp
      (measurable_snd : Measurable (Prod.snd : X × PairScanTally → PairScanTally))).add
        ((mCandidate i).comp measurable_fst)
    have mK := ux.prodMk uy
    cases b
    · exact ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk mK))
    · exact ((measurable_fst.comp measurable_snd).prodMk
        (mK.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have mKeep (i : Fin (c.pairs+c.pairs)) := mKeepSide (slotUpper i) i
  refine ⟨?_,?_,?_⟩
  · intro i
    have hSet := (mActive i).inter (measurableSet_le (measurable_const (a:=α)) ((mCoin i).comp measurable_fst))
    have he : (fun w : X × PairScanTally => ((cfg w.1).request α).needs i w.2) =
        (fun w => if (cfg w.1).active i w.2 ∧ α ≤ (cfg w.1).slotCoin i then true else false) := by
      funext x
      change decide ((cfg x.1).active i x.2 ∧ α ≤ (cfg x.1).slotCoin i) = _
      split_ifs with h
      · exact decide_eq_true h
      · exact decide_eq_false h
    change Measurable (fun w : X × PairScanTally => ((cfg w.1).request α).needs i w.2)
    rw [he]
    exact Measurable.ite hSet measurable_const measurable_const
  · intro i
    exact Measurable.ite (mActive i) (mKeep i) measurable_snd
  · intro i
    have hGate : Measurable (fun p : X × PairScanTally × B =>
        screenGate c.correctionSize α ((cfg p.1).gateCount (slotUpper i) p.2.2 ((cfg p.1).slotCandidate i))) :=
      (measurable_of_countable (screenGate c.correctionSize α)).comp
        ((rawCorrection_joint_meas (slotUpper i) (c.correctionSize-1) c.threshold).comp
          ((measurable_snd.comp measurable_snd).prodMk ((mCandidate i).comp measurable_fst)))
    have mU := PairScanTally.consume_meas.comp (measurable_fst.comp
      (measurable_snd : Measurable (Prod.snd : X × PairScanTally × B → PairScanTally × B)))
    exact Measurable.ite (measurableSet_lt ((mCoin i).comp measurable_fst) hGate)
      ((mKeep i).comp (measurable_fst.prodMk mU)) mU

theorem rawScan_joint_block_law (α : ℝ) (P : Measure ℝ) [IsProbabilityMeasure P]
    (D : Measure c.RawScanData) :
    let n := c.pairs+c.pairs
    let R := copies (copies P (c.correctionSize-1)) n
    let s : PairScanTally := (0,((0,0),(0,0)))
    let future := List.finRange n
    (D.prod R).map (fun z : c.RawScanData × (Fin n → Reports (c.correctionSize-1)) =>
      (z.1,((c.rawScanConfig z.1.1 z.1.2).request α).labelled z.2 future s)) =
      (D.prod R).map (fun z : c.RawScanData × (Fin n → Reports (c.correctionSize-1)) =>
        (z.1,(c.rawScanConfig z.1.1 z.1.2).bothSides α (blockAt (fun _ => 0) z.2))) := by
  let n := c.pairs+c.pairs
  let s : PairScanTally := (0,((0,0),(0,0)))
  let future := List.finRange n
  have hN : future.Nodup := List.nodup_finRange n
  have h := (c.rawScanFamily α).joint_simulation D (copies P (c.correctionSize-1)) future hN s
  dsimp only at h ⊢
  convert h using 2
  funext z
  congr 1
  let cfg := c.rawScanConfig z.1.1 z.1.2
  rw [cfg.bothSides_eq_sequentialIndex]
  have hLen : future.length ≤ n := by simp [future]
  have hSeq := (cfg.request α).sequential_eq_index Prod.fst
    (cfg.request_skip_used α) (cfg.request_read_used α) (blockAt (fun _ => 0) z.2) future hLen s
  simpa only [s,cfg,future,n,Nat.zero_add,blockAt_below] using hSeq.symm

end
end V8.RealModel.ScreenReadPlan