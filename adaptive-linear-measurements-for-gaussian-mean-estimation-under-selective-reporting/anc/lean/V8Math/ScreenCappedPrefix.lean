import V8Math.ScreenCoinStops
import V8Math.ScreenScanCap

open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 680000

namespace V8.RealModel.ScreenReadPlan
noncomputable section

open private drawStop_active from V8Math.ScreenCoinStops

/-- The immediate successes among the first draws of a side. -/
def immediateCount (α : ℝ) (coin : ℕ → ℝ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, if coin i < α then 1 else 0

theorem immediateCount_succ (α : ℝ) (coin : ℕ → ℝ) (j : ℕ) :
    immediateCount α coin (j+1) = immediateCount α coin j+(if coin j < α then 1 else 0) := by
  simp only [immediateCount,Finset.sum_range_succ]

def failureIndicator (u : ScanState) : ℕ := if u.failed = true then 1 else 0

private theorem active_step_accounting {k opening blocks r : ℕ} (α : ℝ)
    (count : ℕ → ℝ → ℕ) (u : ScanState) (i : ℕ) (candidate coin : ℝ)
    (hUsed : u.used ≤ blocks) (hAct : ¬ (u.failed = true ∨ k ≤ u.retained ∨ opening ≤ i)) :
    let v := scanStep k opening blocks r α count u i candidate coin
    let f : ℕ := if coin < α then 1 else 0
    v.used+f+failureIndicator v = u.used+1 ∧
      u.retained+f ≤ v.retained ∧ (v.failed = true → v.used = blocks ∧ v.retained < k) := by
  have hF : u.failed = false := by
    cases hf : u.failed
    · rfl
    · exact (hAct (Or.inl hf)).elim
  have hK : u.retained < k := Nat.lt_of_not_ge (fun h => hAct (Or.inr (Or.inl h)))
  dsimp only
  rw [scanStep,ite_eq_right hAct]
  by_cases hα : coin < α
  · simp [hα,ScanState.keep,failureIndicator,hF]
  · rw [ite_eq_right hα,ite_eq_right hα]
    by_cases hb : u.used < blocks
    · rw [ite_eq_left hb]
      split <;> simp [ScanState.keep,ScanState.consume,failureIndicator,hF]
    · rw [ite_eq_right hb]
      have hEq : u.used = blocks := hUsed.antisymm (Nat.le_of_not_gt hb)
      simp [failureIndicator,hEq,hK]

variable {N m : ℕ} (c : ScreenReadPlan N m)

abbrev sidePrefix (α : ℝ) (upper : Bool) (s : c.screenSeed.space)
    (y : BatchReplay.Answers m) (u : ScanState) (j : ℕ) : ScanState :=
  scan c.retained (c.openingCount y) (c.blocksAvailable y) c.correctionSize α
    (fun b w => c.blockCount upper b y w) (fun i => c.candidate upper i y)
    (fun i => c.scanCoin upper i s) u j

private theorem sidePrefix_succ (α : ℝ) (upper : Bool) (s : c.screenSeed.space)
    (y : BatchReplay.Answers m) (u : ScanState) (j : ℕ) :
    c.sidePrefix α upper s y u (j+1) =
      scanStep c.retained (c.openingCount y) (c.blocksAvailable y) c.correctionSize α
        (fun b w => c.blockCount upper b y w) (c.sidePrefix α upper s y u j) j
        (c.candidate upper j y) (c.scanCoin upper j s) := rfl

theorem sidePrefix_coinAccounting (α : ℝ) (upper : Bool) (s : c.screenSeed.space)
    (y : BatchReplay.Answers m) (u : ScanState) (hUsed : u.used ≤ c.blocksAvailable y)
    (hRet : u.retained ≤ c.retained) (j : ℕ) (hj : j ≤ (c.sideCoinDraws α upper s y u).val) :
    let v := c.sidePrefix α upper s y u j
    let f := immediateCount α (fun i => c.scanCoin upper i s) j
    v.used+f+failureIndicator v = u.used+j+failureIndicator u ∧
      u.retained+f ≤ v.retained ∧
      (0 < j → v.failed = true → v.used = c.blocksAvailable y ∧ v.retained < c.retained) := by
  induction j with
  | zero => simp [sidePrefix,immediateCount,scan]
  | succ i ih =>
    let v := c.sidePrefix α upper s y u i
    have hA : ¬ (v.failed = true ∨ c.retained ≤ v.retained ∨ c.openingCount y ≤ i) :=
      drawStop_active c.retained (c.openingCount y) (c.blocksAvailable y) c.correctionSize α
        (fun b w => c.blockCount upper b y w) (fun j => c.candidate upper j y)
        (fun j => c.scanCoin upper j s) u c.pairs 0 i (Nat.zero_le _) (by
          change i < (c.sideCoinDraws α upper s y u).val
          omega)
    have hF : failureIndicator v = 0 := by
      unfold failureIndicator
      exact ite_eq_right (fun h => hA (Or.inl h))
    have hAvail : v.used ≤ c.blocksAvailable y :=
      (scan_limits (fun j => c.candidate upper j y) (fun j => c.scanCoin upper j s)
        (count := fun b w => c.blockCount upper b y w) hRet hUsed i).2
    have hstep := active_step_accounting (r := c.correctionSize) α (fun b w => c.blockCount upper b y w) v i
      (c.candidate upper i y) (c.scanCoin upper i s) hAvail hA
    obtain ⟨h0,h1,_⟩ := ih (Nat.le_of_succ_le hj)
    change v.used+immediateCount α (fun a => c.scanCoin upper a s) i+failureIndicator v =
      u.used+i+failureIndicator u at h0
    change u.retained+immediateCount α (fun a => c.scanCoin upper a s) i ≤ v.retained at h1
    rw [hF, Nat.add_zero] at h0
    dsimp only
    rw [sidePrefix_succ,immediateCount_succ]
    dsimp only [v] at h0 h1 hstep
    exact ⟨by omega,by omega,fun _ => hstep.2.2⟩

theorem runSide_coinAccounting (α : ℝ) (upper : Bool) (s : c.screenSeed.space)
    (y : BatchReplay.Answers m) (u : ScanState) (hUsed : u.used ≤ c.blocksAvailable y)
    (hRet : u.retained ≤ c.retained) :
    let draws := (c.sideCoinDraws α upper s y u).val
    let v := c.runSide α upper s y u
    let f := immediateCount α (fun i => c.scanCoin upper i s) draws
    v.used+f+failureIndicator v = u.used+draws+failureIndicator u ∧
      u.retained+f ≤ v.retained ∧
      (0 < draws → v.failed = true → v.used = c.blocksAvailable y ∧ v.retained < c.retained) := by
  dsimp only
  rw [c.runSide_eq_at_drawStop]
  exact c.sidePrefix_coinAccounting α upper s y u hUsed hRet _ le_rfl

theorem runSide_new_failure (α : ℝ) (upper : Bool) (s : c.screenSeed.space)
    (y : BatchReplay.Answers m) (u : ScanState) (hUsed : u.used ≤ c.blocksAvailable y)
    (hRet : u.retained ≤ c.retained) (hStart : u.failed = false)
    (hFail : (c.runSide α upper s y u).failed = true) :
    (c.runSide α upper s y u).used = c.blocksAvailable y ∧
      (c.runSide α upper s y u).retained < c.retained := by
  have hDraw : 0 < (c.sideCoinDraws α upper s y u).val := by
    by_contra! h
    have hzero : (c.sideCoinDraws α upper s y u).val = 0 := by omega
    rw [c.runSide_eq_at_drawStop,hzero,scan,hStart] at hFail
    cases hFail
  exact (c.runSide_coinAccounting α upper s y u hUsed hRet).2.2 hDraw hFail

end
end V8.RealModel.ScreenReadPlan
