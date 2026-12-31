import V8Math.ScreenFailurePrefix
import V8Math.ScreenCoinActualLaw
import V8Math.ScreenOpeningLaw

open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace V8.RealModel.ScreenReadPlan
noncomputable section

variable {N m : ℕ} (c : ScreenReadPlan N m)

theorem chronologicalPrefix_count_eq (α : ℝ) (y : BatchReplay.Answers m)
    (s : c.screenSeed.space) (b : ℕ) (hb : b ≤ c.pairs) :
    let a := (c.sideCoinDraws α true s y (.begin 0)).val
    coinPrefixCount α (c.chronologicalCoins α y s) (a+b) =
      immediateCount α (fun i => c.scanCoin true i s) a+
        immediateCount α (fun i => c.scanCoin false i s) b := by
  let a := (c.sideCoinDraws α true s y (.begin 0)).val
  have ha : a ≤ c.pairs := Nat.le_of_lt_succ (c.sideCoinDraws α true s y (.begin 0)).isLt
  change coinPrefixCount α (c.chronologicalCoins α y s) (a+b) = _
  rw [coinPrefixCount, immediateCount_add]
  apply congrArg₂ (· + ·)
  · unfold immediateCount
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < a := Finset.mem_range.mp hi
    have hin : i < c.pairs := hi'.trans_le ha
    rw [coinAt,dite_eq_left (show i < c.pairs+c.pairs by omega)]
    exact congrArg (fun z : ℝ => if z < α then (1:ℕ) else 0)
      (c.chronologicalCoins_upper α y s ⟨i,hin⟩ hi')
  · unfold immediateCount
    apply Finset.sum_congr rfl
    intro i hi
    have hin : i < c.pairs := (Finset.mem_range.mp hi).trans_le hb
    change (if coinAt (c.chronologicalCoins α y s) (a+i) < α then (1:ℕ) else 0) =
      if c.scanCoin false i s < α then 1 else 0
    rw [coinAt,dite_eq_left (show a+i < c.pairs+c.pairs by omega)]
    exact congrArg (fun z : ℝ => if z < α then (1:ℕ) else 0)
      (c.chronologicalCoins_lower α y s ⟨i,hin⟩)

abbrev upperFinal (α : ℝ) (s : c.screenSeed.space) (y : BatchReplay.Answers m) : ScanState :=
  c.runSide α true s y (.begin 0)

abbrev lowerFinal (α : ℝ) (s : c.screenSeed.space) (y : BatchReplay.Answers m) : ScanState :=
  c.runSide α false s y (lowerStart (c.upperFinal α s y))

/-- A block failure in the actual scan occurs after a prefix with too few immediate successes. -/
theorem capped_failure_prefix (α : ℝ) (y : BatchReplay.Answers m) (s : c.screenSeed.space)
    (hFail : (c.lowerFinal α s y).failed = true) :
    ∃ j ≤ c.pairs+c.pairs,
      coinPrefixCount α (c.chronologicalCoins α y s) j < 2*c.retained ∧
      j-coinPrefixCount α (c.chronologicalCoins α y s) j = c.blocksAvailable y+1 := by
  let u := c.upperFinal α s y
  let v := c.lowerFinal α s y
  let a := (c.sideCoinDraws α true s y (.begin 0)).val
  let b := (c.sideCoinDraws α false s y (lowerStart u)).val
  let f := immediateCount α (fun i => c.scanCoin true i s) a
  let g := immediateCount α (fun i => c.scanCoin false i s) b
  have ha : a ≤ c.pairs := Nat.le_of_lt_succ (c.sideCoinDraws α true s y (.begin 0)).isLt
  have hb : b ≤ c.pairs := Nat.le_of_lt_succ (c.sideCoinDraws α false s y (lowerStart u)).isLt
  have hU : u.retained ≤ c.retained ∧ u.used ≤ c.blocksAvailable y :=
    scan_limits (opening := c.openingCount y) (r := c.correctionSize) (α := α)
      (count := fun j w => c.blockCount true j y w)
      (fun j => c.candidate true j y) (fun j => c.scanCoin true j s)
      (u := ScanState.begin 0) (Nat.zero_le _) (Nat.zero_le _) c.pairs
  have hV : v.retained ≤ c.retained ∧ v.used ≤ c.blocksAvailable y :=
    scan_limits (opening := c.openingCount y) (r := c.correctionSize) (α := α)
      (count := fun j w => c.blockCount false j y w)
      (fun j => c.candidate false j y) (fun j => c.scanCoin false j s)
      (u := lowerStart u) (Nat.zero_le _) hU.2 c.pairs
  obtain ⟨hu₁,hu₂,_⟩ := c.runSide_coinAccounting α true s y (.begin 0)
    (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨hv₁,hv₂,_⟩ := c.runSide_coinAccounting α false s y (lowerStart u) hU.2 (Nat.zero_le _)
  have hu : u.used+f+failureIndicator u = a := by
    change u.used+f+failureIndicator u = 0+a+failureIndicator (.begin 0) at hu₁
    simpa only [Nat.zero_add, failureIndicator, ScanState.begin, Bool.false_eq_true, ite_false,
      Nat.add_zero] using hu₁
  have huF : f ≤ u.retained := by
    change 0+f ≤ u.retained at hu₂
    simpa only [Nat.zero_add] using hu₂
  have hfV : failureIndicator v = 1 := by
    change v.failed = true at hFail
    simp [failureIndicator,hFail]
  have hv : v.used+g+1 = u.used+b+failureIndicator u := by
    change v.used+g+failureIndicator v = u.used+b+failureIndicator u at hv₁
    rwa [hfV] at hv₁
  have hvG : g ≤ v.retained := by
    change 0+g ≤ v.retained at hv₂
    simpa only [Nat.zero_add] using hv₂
  have hB : v.used = c.blocksAvailable y ∧ u.retained+v.retained < 2*c.retained := by
    by_cases hUp : u.failed = true
    · obtain ⟨hUse,hRet⟩ := c.runSide_new_failure α true s y (.begin 0)
        (Nat.zero_le _) (Nat.zero_le _) rfl hUp
      have hMono := (scan_used_mono c.retained (c.openingCount y) (c.blocksAvailable y)
        c.correctionSize α (fun j w => c.blockCount false j y w)
        (fun j => c.candidate false j y) (fun j => c.scanCoin false j s) (lowerStart u))
          (Nat.zero_le c.pairs)
      change u.used ≤ v.used at hMono
      change u.used = c.blocksAvailable y at hUse
      change u.retained < c.retained at hRet
      exact ⟨by omega,by omega⟩
    · have hUp0 : u.failed = false := by
        cases h' : u.failed
        · rfl
        · exact (hUp h').elim
      obtain ⟨hUse,hRet⟩ := c.runSide_new_failure α false s y (lowerStart u) hU.2
        (Nat.zero_le _) hUp0 hFail
      change v.retained < c.retained at hRet
      exact ⟨hUse,by omega⟩
  have hCount : coinPrefixCount α (c.chronologicalCoins α y s) (a+b) = f+g :=
    c.chronologicalPrefix_count_eq α y s b hb
  refine ⟨a+b,by omega,?_⟩
  rw [hCount]
  exact ⟨by omega,by omega⟩

theorem capped_failure_needs_blocks (α : ℝ) (y : BatchReplay.Answers m)
    (s : c.screenSeed.space) (hFail : (c.lowerFinal α s y).failed = true) :
    c.blocksAvailable y+1 ≤
      ScreenGrid.failuresBefore α (2*c.retained) (c.chronologicalCoins α y s) := by
  obtain ⟨j,hj,hk,hf⟩ := c.capped_failure_prefix α y s hFail
  rw [← hf]
  exact prefix_le_failuresBefore α (c.chronologicalCoins α y s) hj hk

/-- Every actual overspend or block failure lies in one of the two paper quota events. -/
theorem capped_failure_covered (α : ℝ) (y : BatchReplay.Answers m)
    (s : c.screenSeed.space) (hr : 1 < c.correctionSize)
    (hBad : m-c.pairs < c.openingCount y ∨ (c.lowerFinal α s y).failed = true) :
    let F := ScreenGrid.failuresBefore α (2*c.retained) (c.chronologicalCoins α y s)
    28 < F ∨ m-c.pairs < c.openingCount y+(c.correctionSize-1)*F := by
  let F := ScreenGrid.failuresBefore α (2*c.retained) (c.chronologicalCoins α y s)
  change 28 < F ∨ m-c.pairs < c.openingCount y+(c.correctionSize-1)*F
  by_cases hO : m-c.pairs < c.openingCount y
  · exact Or.inr (hO.trans_le (Nat.le_add_right _ _))
  · have hF : c.blocksAvailable y+1 ≤ F :=
      c.capped_failure_needs_blocks α y s (hBad.resolve_left hO)
    let q := (m-c.pairs-c.openingCount y)/(c.correctionSize-1)
    change min 28 q+1 ≤ F at hF
    by_cases hq : 28 ≤ q
    · rw [min_eq_left hq] at hF
      exact Or.inl (by omega)
    · rw [min_eq_right (show q ≤ 28 by omega)] at hF
      have hQ : q < F := by omega
      have hM₀ := (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hr)).mp hQ
      have hM : m-c.pairs-c.openingCount y < (c.correctionSize-1)*F := by
        simpa only [Nat.mul_comm] using hM₀
      exact Or.inr (by omega)

/-- Any marked suffix or prefix that only uses opened pairs cannot avoid an opening shortage. -/
theorem marked_short_of_opening_short {S : Type} [MeasurableSpace S] (w : S × Reports N)
    (mark : SlotMask c.pairs)
    (hm : ∀ i, mark i = true → openingBit c.threshold (c.pairReports w.2 i) = true)
    (hO : c.openingCount (c.record w) < c.retained) :
    slotCount mark < c.retained := by
  let f : {i // mark i = true} → {i // c.qualified (c.record w) i = true} := fun i =>
    ⟨i.1,(c.record_qualified_eq_openingBit w i.1).trans (hm i.1 i.2)⟩
  have hf : Function.Injective f := by
    intro a b he
    have he' := congrArg (fun x : {i // c.qualified (c.record w) i = true} => x.val) he
    exact Subtype.ext he'
  exact (Fintype.card_le_of_injective f hf).trans_lt hO

theorem above_count_short_of_opening_short {S : Type} [MeasurableSpace S] (w : S × Reports N)
    (values : Reports c.pairs) (q : ℝ)
    (hm : ∀ i, q < values i → openingBit c.threshold (c.pairReports w.2 i) = true)
    (hO : c.openingCount (c.record w) < c.retained) :
    (∑ i : Fin c.pairs, if q < values i then (1:ℕ) else 0) < c.retained := by
  let mark : SlotMask c.pairs := fun i => if q < values i then true else false
  have hmark (i : Fin c.pairs) (hi : mark i = true) :
      openingBit c.threshold (c.pairReports w.2 i) = true := by
    by_cases h : q < values i
    · exact hm i h
    · simp [mark,h] at hi
  have h := c.marked_short_of_opening_short w mark hmark hO
  have he : slotCount mark = ∑ i : Fin c.pairs, if q < values i then (1:ℕ) else 0 := by
    change Fintype.card {i // mark i = true} = _
    rw [Fintype.card_subtype,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : q < values i <;> simp [mark,h]
  exact he ▸ h

end
end V8.RealModel.ScreenReadPlan
