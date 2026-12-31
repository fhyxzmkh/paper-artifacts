import V8Math.ScreenScanSequential
import V8Math.ScreenScanCap

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace V8.RealModel.ScreenReadPlan
noncomputable section

abbrev SideTally := ℕ × ℝ
abbrev PairScanTally := ℕ × (SideTally × SideTally)

def PairScanTally.side (u : PairScanTally) (upper : Bool) : SideTally :=
  if upper then u.2.1 else u.2.2

def PairScanTally.store (u : PairScanTally) (upper : Bool) (v : SideTally) : PairScanTally :=
  (u.1,if upper then (v,u.2.2) else (u.2.1,v))

def PairScanTally.keep (u : PairScanTally) (upper : Bool) (x : ℝ) : PairScanTally :=
  u.store upper ((u.side upper).1+1,(u.side upper).2+x)

def PairScanTally.consume (u : PairScanTally) : PairScanTally := (u.1+1,u.2)

def slotUpper {n : ℕ} (i : Fin (n+n)) : Bool := decide (i.val < n)

def slotRank {n : ℕ} (i : Fin (n+n)) : ℕ := if slotUpper i then i.val else i.val-n

structure UncappedScan (n r : ℕ) where
  opening : ℕ
  retained : ℕ
  candidate : Bool → ℕ → ℝ
  coin : Bool → ℕ → ℝ
  gateCount : Bool → Reports (r-1) → ℝ → ℕ

variable {n r : ℕ}

def UncappedScan.active (c : UncappedScan n r) (i : Fin (n+n)) (u : PairScanTally) : Prop :=
  slotRank i < c.opening ∧ (u.side (slotUpper i)).1 < c.retained

instance UncappedScan.active_decidable (c : UncappedScan n r) (i : Fin (n+n)) (u : PairScanTally) :
    Decidable (c.active i u) := by unfold UncappedScan.active; infer_instance

def UncappedScan.slotCandidate (c : UncappedScan n r) (i : Fin (n+n)) :=
  c.candidate (slotUpper i) (slotRank i)

def UncappedScan.slotCoin (c : UncappedScan n r) (i : Fin (n+n)) :=
  c.coin (slotUpper i) (slotRank i)

def UncappedScan.request (c : UncappedScan n r) (α : ℝ) :
    ScanRequest (Fin (n+n)) (Reports (r-1)) PairScanTally where
  needs := fun i u => decide (c.active i u ∧ α ≤ c.slotCoin i)
  skip := fun i u => if c.active i u then u.keep (slotUpper i) (c.slotCandidate i) else u
  read := fun i u w =>
    if c.slotCoin i < screenGate r α (c.gateCount (slotUpper i) w (c.slotCandidate i)) then
      u.consume.keep (slotUpper i) (c.slotCandidate i) else u.consume

theorem UncappedScan.request_skip_used (c : UncappedScan n r) (α : ℝ) (i : Fin (n+n)) (u : PairScanTally) :
    ((c.request α).skip i u).1 = u.1 := by
  simp only [UncappedScan.request]
  split_ifs <;> rfl

theorem UncappedScan.request_read_used (c : UncappedScan n r) (α : ℝ) (i : Fin (n+n))
    (u : PairScanTally) (a : Reports (r-1)) :
    ((c.request α).read i u a).1 = u.1+1 := by
  simp only [UncappedScan.request]
  split_ifs <;> rfl

theorem PairScanTally.keep_same (u : PairScanTally) (upper : Bool) (x : ℝ) :
    (u.keep upper x).side upper = ((u.side upper).1+1,(u.side upper).2+x) := by
  cases upper <;> rfl

theorem PairScanTally.keep_other (u : PairScanTally) (upper : Bool) (x : ℝ) :
    (u.keep upper x).side (!upper) = u.side (!upper) := by
  cases upper <;> rfl

def PairScanTally.toScanState (u : PairScanTally) (upper : Bool) : ScanState :=
  ⟨u.1,(u.side upper).1,(u.side upper).2,false⟩

theorem UncappedScan.request_matches_step (c : UncappedScan n r) (α : ℝ) (b : ℕ)
    (block : ℕ → Reports (r-1)) (i : Fin (n+n)) (u : PairScanTally) (hb : u.1 < b) :
    let side := slotUpper i
    let rank := slotRank i
    let q := c.request α
    let w := if q.needs i u then q.read i u (block u.1) else q.skip i u
    w.toScanState side =
      scanStep c.retained c.opening b r α (fun j z => c.gateCount side (block j) z)
        (u.toScanState side) rank (c.candidate side rank) (c.coin side rank) := by
  let side := slotUpper i
  change (if (c.request α).needs i u then (c.request α).read i u (block u.1) else
    (c.request α).skip i u).toScanState side = _
  have hE : c.slotCoin i = c.coin side (slotRank i) := rfl
  have hV : c.slotCandidate i = c.candidate side (slotRank i) := rfl
  by_cases hA : c.active i u
  · have hStart : ¬ ((u.toScanState side).failed = true ∨
        c.retained ≤ (u.toScanState side).retained ∨ c.opening ≤ slotRank i) := by
      intro h
      rcases h with h | h | h
      · exact Bool.noConfusion h
      · exact (not_le.mpr hA.2) h
      · exact (not_le.mpr hA.1) h
    rw [scanStep,ite_eq_right hStart]
    by_cases hα : c.slotCoin i < α
    · have hNeed : (c.request α).needs i u = false := by
        simp [UncappedScan.request,hA,not_le.mpr hα]
      rw [ite_eq_right (by simp [hNeed]),ite_eq_left (hE ▸ hα)]
      have hSkip : (c.request α).skip i u = u.keep side (c.slotCandidate i) := by
        exact ite_eq_left hA
      rw [hSkip,hV]
      change (u.keep side (c.candidate side (slotRank i))).toScanState side =
        (u.toScanState side).keep (c.candidate side (slotRank i))
      cases side <;> rfl
    · have hNeed : (c.request α).needs i u = true := by
        simp [UncappedScan.request,hA,le_of_not_gt hα]
      rw [ite_eq_left hNeed,ite_eq_right (hE ▸ hα),ite_eq_left (show (u.toScanState side).used < b from hb)]
      change (if c.slotCoin i < screenGate r α (c.gateCount side (block u.1) (c.slotCandidate i)) then
          u.consume.keep side (c.slotCandidate i) else u.consume).toScanState side = _
      rw [hE,hV]
      by_cases hGate : c.coin side (slotRank i) <
          screenGate r α (c.gateCount side (block u.1) (c.candidate side (slotRank i)))
      · rw [ite_eq_left hGate]
        change _ = (if c.coin side (slotRank i) <
          screenGate r α (c.gateCount side (block u.1) (c.candidate side (slotRank i))) then _ else _)
        rw [ite_eq_left hGate]
        cases hs : slotUpper i <;> simp [side,hs,PairScanTally.toScanState,PairScanTally.consume,
          PairScanTally.keep,PairScanTally.store,PairScanTally.side,ScanState.keep,ScanState.consume]
      · rw [ite_eq_right hGate]
        change _ = (if c.coin side (slotRank i) <
          screenGate r α (c.gateCount side (block u.1) (c.candidate side (slotRank i))) then _ else _)
        rw [ite_eq_right hGate]
        rfl
  · have hStop : (u.toScanState side).failed = true ∨
        c.retained ≤ (u.toScanState side).retained ∨ c.opening ≤ slotRank i :=
      Or.inr (or_comm.mp ((not_and_or.mp hA).imp le_of_not_gt le_of_not_gt))
    have hNeed : (c.request α).needs i u = false := by simp [UncappedScan.request,hA]
    have hSkip : (c.request α).skip i u = u := ite_eq_right hA
    rw [ite_eq_right (by simp [hNeed]),hSkip,scanStep,ite_eq_left hStop]
end
end V8.RealModel.ScreenReadPlan