import V8Math.ScreenUncappedLaw
import V8Math.ScreenLabelledAcceptance

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace V8.RealModel.ScreenReadPlan
noncomputable section

variable {n r : ℕ}

def UncappedScan.runSide (c : UncappedScan n r) (α : ℝ) (blocks : ℕ → Reports (r-1))
    (side : Bool) (start : PairScanTally) (j : ℕ) (hj : j ≤ n) : PairScanTally :=
  (c.request α).sequentialIndex Prod.fst blocks (sideSlots side j hj) start

theorem UncappedScan.runSide_used_le (c : UncappedScan n r) (α : ℝ)
    (blocks : ℕ → Reports (r-1)) (side : Bool) (start : PairScanTally) (j : ℕ) (hj : j ≤ n) :
    (c.runSide α blocks side start j hj).1 ≤ start.1+j := by
  simpa only [UncappedScan.runSide,sideSlots,List.length_ofFn] using
    (c.request α).sequentialIndex_used_le Prod.fst
      (c.request_skip_used α) (c.request_read_used α) blocks (sideSlots side j hj) start

theorem UncappedScan.runSide_succ (c : UncappedScan n r) (α : ℝ)
    (blocks : ℕ → Reports (r-1)) (side : Bool) (start : PairScanTally) {j : ℕ} (hj : j+1 ≤ n) :
    let u := c.runSide α blocks side start j (j.le_succ.trans hj)
    let i := sideSlot side (⟨j,hj⟩ : Fin n)
    let q := c.request α
    c.runSide α blocks side start (j+1) hj = if q.needs i u then q.read i u (blocks u.1) else q.skip i u := by
  simp only [UncappedScan.runSide,sideSlots_succ (j:=j) side hj,ScanRequest.sequentialIndex,
    List.foldl_append,List.foldl_cons,List.foldl_nil]
  rfl

theorem UncappedScan.runSide_eq_scan (c : UncappedScan n r) (α : ℝ)
    (blocks : ℕ → Reports (r-1)) (side : Bool) (start : PairScanTally) {b j : ℕ}
    (hj : j ≤ n) (hb : start.1+j ≤ b) :
    (c.runSide α blocks side start j hj).toScanState side =
      scan c.retained c.opening b r α (fun i v => c.gateCount side (blocks i) v)
        (c.candidate side) (c.coin side) (start.toScanState side) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < n := by omega
    have hPrev : start.1+j ≤ b := by omega
    have hUsed := (c.runSide_used_le α blocks side start j hj'.le).trans_lt
      (show start.1+j < b by omega)
    have hStep := c.request_matches_step α b blocks (sideSlot side ⟨j,hj'⟩)
      (c.runSide α blocks side start j hj'.le) hUsed
    simp only [sideSlot_upper,sideSlot_rank] at hStep
    rw [c.runSide_succ α blocks side start hj,hStep,scan,ih hj'.le hPrev]

theorem UncappedScan.runSide_other (c : UncappedScan n r) (α : ℝ)
    (blocks : ℕ → Reports (r-1)) (side : Bool) (start : PairScanTally) {j : ℕ} (hj : j ≤ n) :
    (c.runSide α blocks side start j hj).side (!side) = start.side (!side) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [c.runSide_succ α blocks side start hj]
    let u := c.runSide α blocks side start j (j.le_succ.trans hj)
    let i := sideSlot side (⟨j,hj⟩ : Fin n)
    change ((if (c.request α).needs i u then
      (c.request α).read i u (blocks u.1) else (c.request α).skip i u)).side (!side) = _
    have hPrev : u.side (!side) = start.side (!side) := ih (j.le_succ.trans hj)
    have hSide : slotUpper i = side := sideSlot_upper side _
    by_cases hNeed : (c.request α).needs i u = true
    · rw [ite_eq_left hNeed]
      change (if _ then u.consume.keep (slotUpper i) (c.slotCandidate i) else u.consume).side (!side) = _
      rw [hSide]
      split_ifs with hGate
      · rw [PairScanTally.keep_other]
        exact hPrev
      · exact hPrev
    · rw [ite_eq_right hNeed]
      change (if c.active i u then u.keep (slotUpper i) (c.slotCandidate i) else u).side (!side) = _
      rw [hSide]
      split_ifs with hActive
      · rw [PairScanTally.keep_other]
        exact hPrev
      · exact hPrev

def UncappedScan.bothSides (c : UncappedScan n r) (α : ℝ) (blocks : ℕ → Reports (r-1)) :
    PairScanTally :=
  c.runSide α blocks false (c.runSide α blocks true (0,((0,0),(0,0))) n le_rfl) n le_rfl

theorem UncappedScan.bothSides_eq_sequentialIndex (c : UncappedScan n r) (α : ℝ)
    (blocks : ℕ → Reports (r-1)) :
    c.bothSides α blocks = (c.request α).sequentialIndex Prod.fst blocks
      (List.finRange (n+n)) (0,((0,0),(0,0))) := by
  rw [← sideSlots_full]
  unfold UncappedScan.bothSides UncappedScan.runSide ScanRequest.sequentialIndex
  rw [List.foldl_append]

theorem UncappedScan.bothSides_eq_scan (c : UncappedScan n r) (α : ℝ)
    (blocks : ℕ → Reports (r-1)) :
    let u := scan c.retained c.opening (n+n) r α (fun i v => c.gateCount true (blocks i) v)
      (c.candidate true) (c.coin true) (.begin 0) n
    let v := scan c.retained c.opening (n+n) r α (fun i x => c.gateCount false (blocks i) x)
      (c.candidate false) (c.coin false) (lowerStart u) n
    (c.bothSides α blocks).toScanState false = v ∧
      (c.bothSides α blocks).side true = (u.retained,u.total) := by
  dsimp only
  let start : PairScanTally := (0,((0,0),(0,0)))
  let upper := c.runSide α blocks true start n le_rfl
  have hU : upper.toScanState true =
      scan c.retained c.opening (n+n) r α (fun i v => c.gateCount true (blocks i) v)
        (c.candidate true) (c.coin true) (.begin 0) n :=
    c.runSide_eq_scan α blocks true start le_rfl (by simp [start])
  have hB : upper.1 ≤ n := by
    simpa only [upper,start,Prod.fst,Nat.zero_add] using c.runSide_used_le α blocks true start n le_rfl
  have hL := c.runSide_eq_scan α blocks false upper le_rfl (b:=n+n) (Nat.add_le_add_right hB _)
  have h0 : upper.toScanState false = lowerStart (upper.toScanState true) := by
    have h := c.runSide_other α blocks true start (j:=n) le_rfl
    change upper.side false=(0,0) at h
    simp only [PairScanTally.toScanState,lowerStart,h]
  rw [h0,hU] at hL
  refine ⟨hL,?_⟩
  have hOther := c.runSide_other α blocks false upper (j:=n) le_rfl
  change (c.bothSides α blocks).side true=upper.side true at hOther
  exact hOther.trans (congrArg (fun s : ScanState => (s.retained,s.total)) hU)

end
end V8.RealModel.ScreenReadPlan