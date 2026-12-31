import V8Math.ScreenRawCandidates
import V8Math.ScreenScanCap

open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace V8.RealModel.ScreenReadPlan
noncomputable section

theorem scan_replace {k O blocks r : ℕ} (α : ℝ)
    (a b : ℕ → ℝ) (coin : ℕ → ℝ) (d e : ℕ → ℝ → ℕ) (start : ScanState)
    (ha : ∀ j < O, a j=b j) (hd : ∀ j < blocks, ∀ x, d j x=e j x) (i : ℕ) :
    scan k O blocks r α d a coin start i = scan k O blocks r α e b coin start i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [scan,scan,ih]
    let u := scan k O blocks r α e b coin start i
    by_cases hi : i < O
    · rw [ha i hi]
      by_cases hu : u.used < blocks
      · unfold scanStep
        rw [hd u.used hu (b i)]
      · simp only [scanStep,show (scan k O blocks r α e b coin start i).used < blocks ↔ False from iff_false_intro hu,
          ite_false]
    · have h : O ≤ i := le_of_not_gt hi
      simp [scanStep,h]

def rawCorrectionCount (upper : Bool) {r : ℕ} (reports : Reports r) (c v : ℝ) : ℕ :=
  ∑ j, if upper then (if reports j < v-c then 1 else 0) else (if v+c < reports j then 1 else 0)

theorem rawCorrectionCount_le (upper : Bool) {r : ℕ} (reports : Reports r) (c v : ℝ) :
    rawCorrectionCount upper reports c v ≤ r := by
  unfold rawCorrectionCount
  calc
    _ ≤ ∑ _ : Fin r, 1 := Finset.sum_le_sum fun i _ => by split <;> split <;> decide
    _ = r := by simp

variable {N m : ℕ} (c : ScreenReadPlan N m)

def rawCappedBlockCount (upper : Bool) (blocks : Fin 28 → Reports (c.correctionSize-1))
    (j : ℕ) (v : ℝ) : ℕ :=
  if hj : j < 28 then rawCorrectionCount upper (blocks ⟨j,hj⟩) c.threshold v else 0

def rawRunSide (α : ℝ) (upper : Bool) (coins : c.screenSeed.space)
    (pairs : Fin c.pairs → ℝ × ℝ) (blocks : Fin 28 → Reports (c.correctionSize-1))
    (start : ScanState) : ScanState :=
  let O := rawOpeningTally c.threshold pairs
  let b := screenCorrectionBlocks c.pairs m O c.correctionSize
  scan c.retained O b c.correctionSize α
    (c.rawCappedBlockCount upper blocks) (c.rawCandidate upper pairs)
    (fun j => c.scanCoin upper j coins) start c.pairs

def rawScreenReadout (α : ℝ) (coins : c.screenSeed.space)
    (pairs : Fin c.pairs → ℝ × ℝ) (blocks : Fin 28 → Reports (c.correctionSize-1)) : ℝ :=
  let O := rawOpeningTally c.threshold pairs
  let u := c.rawRunSide α true coins pairs blocks (.begin 0)
  let v := c.rawRunSide α false coins pairs blocks (lowerStart u)
  if O < c.retained ∨ m-c.pairs < O ∨ u.retained ≠ c.retained ∨ v.retained ≠ c.retained ∨ v.failed = true
  then 0 else (u.total+v.total)/(2*(c.retained:ℝ))

theorem record_runSide_eq_raw (α : ℝ) (upper : Bool) (w : c.screenSeed.space × Reports N)
    (h : c.retained ≤ c.openingCount (c.record w) ∧ c.openingCount (c.record w) ≤ m-c.pairs)
    (init : ScanState) :
    c.runSide α upper w.1 (c.record w) init =
      c.rawRunSide α upper w.1 (c.pairReports w.2) (c.correctionBlocks w.2) init := by
  unfold runSide rawRunSide
  have hO := c.record_openingCount_eq_tally w
  rw [← hO]
  apply scan_replace
  · exact fun j hj => c.record_candidate_eq_raw w upper hj h
  · intro j hj v
    have hJ : j < 28 := hj.trans_le (min_le_left ..)
    rw [rawCappedBlockCount,dite_eq_left hJ]
    exact c.record_blockCount_eq w h upper ⟨j,hJ⟩ hj v

theorem screenedStrategy_raw_output (α : ℝ) (w : c.screenSeed.space × Reports N) :
    (c.screenedStrategy α).output w =
      clipLocation (c.rawScreenReadout α w.1 (c.pairReports w.2) (c.correctionBlocks w.2)) := by
  rw [c.screenedStrategy_output]
  congr 1
  unfold scanReadout rawScreenReadout
  dsimp only
  rw [← c.record_openingCount_eq_tally w]
  by_cases h : c.retained ≤ c.openingCount (c.record w) ∧ c.openingCount (c.record w) ≤ m-c.pairs
  · rw [c.record_runSide_eq_raw α true w h,c.record_runSide_eq_raw α false w h]
  · have hFail : c.openingCount (c.record w) < c.retained ∨ m-c.pairs < c.openingCount (c.record w) :=
      (not_and_or.mp h).imp lt_of_not_ge lt_of_not_ge
    rcases hFail with hF|hF <;> simp [hF]

end
end V8.RealModel.ScreenReadPlan