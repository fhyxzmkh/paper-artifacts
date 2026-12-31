import V8Math.ScreenLabelledAcceptance
import V8Math.ScreenRawOutput
import V8Math.ScreenRawLabels
import V8Math.ScreenMarkMaxGate

open Set
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 420000

namespace V8.RealModel.ScreenReadPlan
noncomputable section

def orientedScore (upper : Bool) (center v : ℝ) := if upper then v-center else center-v

theorem orientedScore_gap (upper : Bool) (center a b : ℝ) :
    |orientedScore upper center a-orientedScore upper center b| = |a-b| := by
  cases upper
  · rw [show orientedScore false center a-orientedScore false center b = -(a-b) by
      simp only [orientedScore,Bool.false_eq_true,ite_false]; ring,abs_neg]
  · rw [show orientedScore true center a-orientedScore true center b = a-b by
      simp only [orientedScore,ite_true]; ring]

theorem orientedScore_max (upper : Bool) (center a b : ℝ) :
    max (orientedScore upper center a) (orientedScore upper center b) =
      orientedScore upper center (if upper then max a b else min a b) := by
  cases upper
  · simp only [orientedScore,Bool.false_eq_true,ite_false]
    rcases le_total a b with h|h
    · rw [max_eq_left (sub_le_sub_left h _),min_eq_left h]
    · rw [max_eq_right (sub_le_sub_left h _),min_eq_right h]
  · simp only [orientedScore,ite_true]
    rcases le_total a b with h|h
    · rw [max_eq_right (sub_le_sub_right h _),max_eq_right h]
    · rw [max_eq_left (sub_le_sub_right h _),max_eq_left h]

theorem orientedScore_le_of_abs_le (upper : Bool) {center x cap : ℝ} (h : |x-center| ≤ cap) :
    orientedScore upper center x ≤ cap := by
  cases upper
  · simp only [orientedScore,Bool.false_eq_true,ite_false]
    linarith only [(abs_le.mp h).1]
  · exact (abs_le.mp h).2

theorem oriented_correction_count {r : ℕ} (upper : Bool) (w : Reports r) (center v c : ℝ) :
    Ranks.below (fun j => orientedScore upper center (w j)) (orientedScore upper center v-c) =
      rawCorrectionCount upper w c v := by
  unfold Ranks.below rawCorrectionCount
  apply Finset.sum_congr rfl
  intro j _
  cases upper
  · simp only [orientedScore,Bool.false_eq_true,ite_false]
    have he : center-w j < center-v-c ↔ v+c < w j := by constructor <;> intro h <;> linarith only [h]
    simp only [he]
  · simp only [orientedScore,ite_true]
    have he : w j-center < v-center-c ↔ w j < v-c := by constructor <;> intro h <;> linarith only [h]
    simp only [he]

theorem oriented_correction_acceptance {r : ℕ} (upper : Bool)
    (w : ScreenGrid.MarkBlock r) (center v c α : ℝ) :
    (fun j => orientedScore upper center (w.1 j),w.2) ∈
      ScreenGrid.correctionAcceptance r α (orientedScore upper center v-c) ↔
      w.2 < screenGate (r+1) α (rawCorrectionCount upper w.1 c v) := by
  change (_ < screenGate _ _ (Ranks.below _ _)) ↔ _
  rw [oriented_correction_count]

variable {N m : ℕ} (c : ScreenReadPlan N m)

def rawLabelledConfig (coins : c.screenSeed.space) (pairs : Fin c.pairs → ℝ×ℝ) :
    UncappedScan c.pairs c.correctionSize :=
  ⟨slotCount (c.rawEligible pairs),c.retained,fun upper => c.rawCandidate upper pairs,
    fun upper i => c.scanCoin upper i coins,
    fun upper w v => rawCorrectionCount upper w c.threshold v⟩

def rawRankMarkBlock (coins : c.screenSeed.space) (blocks : Fin (c.pairs+c.pairs) → Reports (c.correctionSize-1))
    (upper : Bool) (i : Fin c.pairs) : ScreenGrid.MarkBlock (c.correctionSize-1) :=
  (blocks (sideSlot upper i),c.scanCoin upper i.val coins)

private def rawCenteredBlock (center : ℝ) (w : ScreenGrid.MarkBlock (c.correctionSize-1)) :
    ScreenGrid.MarkBlock (c.correctionSize-1) :=
  (fun j => w.1 j-center,w.2)

def rawMarkSideInput (center : ℝ) (coins : c.screenSeed.space)
    (blocks : Fin (c.pairs+c.pairs) → Reports (c.correctionSize-1))
    (pairs : Fin c.pairs → ℝ×ℝ) (upper : Bool) (i : Fin c.pairs) : ScreenGrid.MarkSample (c.correctionSize-1) :=
  let p := pairs i
  let w := ScreenGrid.undoStableSort (c.rawSortKey upper) (pairs,c.rawRankMarkBlock coins blocks upper) i
  ((orientedScore upper center p.1,orientedScore upper center p.2),
    (fun j => orientedScore upper center (w.1 j),w.2))

def rawMarkInputs (center : ℝ) (coins : c.screenSeed.space)
    (blocks : Fin (c.pairs+c.pairs) → Reports (c.correctionSize-1))
    (pairs : Fin c.pairs → ℝ×ℝ) (i : Fin c.pairs) : ScreenGrid.TwoMarkSample (c.correctionSize-1) :=
  (( (pairs i).1-center,(pairs i).2-center),
    (c.rawCenteredBlock center (ScreenGrid.undoStableSort (c.rawSortKey true)
      (pairs,c.rawRankMarkBlock coins blocks true) i),
     c.rawCenteredBlock center (ScreenGrid.undoStableSort (c.rawSortKey false)
      (pairs,c.rawRankMarkBlock coins blocks false) i)))

theorem rawMarkSideInput_at_rank (center : ℝ) (coins : c.screenSeed.space)
    (blocks : Fin (c.pairs+c.pairs) → Reports (c.correctionSize-1))
    (pairs : Fin c.pairs → ℝ×ℝ) (upper : Bool) (i : Fin c.pairs) :
    let p := pairs (Tuple.sort (c.rawSortKey upper pairs) i)
    let w := c.rawRankMarkBlock coins blocks upper i
    c.rawMarkSideInput center coins blocks pairs upper (Tuple.sort (c.rawSortKey upper pairs) i) =
      ((orientedScore upper center p.1,orientedScore upper center p.2),
        (fun j => orientedScore upper center (w.1 j),w.2)) := by
  unfold rawMarkSideInput
  rw [ScreenGrid.undoStableSort_at_rank]

theorem rawMarkSideInput_true (center : ℝ) (coins : c.screenSeed.space)
    (blocks : Fin (c.pairs+c.pairs) → Reports (c.correctionSize-1))
    (pairs : Fin c.pairs → ℝ×ℝ) (i : Fin c.pairs) :
    c.rawMarkSideInput center coins blocks pairs true i =
      ScreenGrid.firstMark (c.rawMarkInputs center coins blocks pairs i) := rfl

theorem rawMarkSideInput_false (center : ℝ) (coins : c.screenSeed.space)
    (blocks : Fin (c.pairs+c.pairs) → Reports (c.correctionSize-1))
    (pairs : Fin c.pairs → ℝ×ℝ) (i : Fin c.pairs) :
    c.rawMarkSideInput center coins blocks pairs false i =
      ScreenGrid.reflectMark (ScreenGrid.secondMark (c.rawMarkInputs center coins blocks pairs i)) := by
  simp only [rawMarkSideInput,rawMarkInputs,ScreenGrid.reflectMark,ScreenGrid.secondMark,
    orientedScore,Bool.false_eq_true,ite_false,rawCenteredBlock,neg_sub]

def rawSideMark (α cap center : ℝ) (coins : c.screenSeed.space)
    (blocks : Fin (c.pairs+c.pairs) → Reports (c.correctionSize-1))
    (pairs : Fin c.pairs → ℝ×ℝ) (upper : Bool) (i : Fin c.pairs) : ℝ :=
  ScreenGrid.boundedMark cap
    (ScreenGrid.markedMaximum (c.correctionSize-1) α c.threshold
      (c.rawMarkSideInput center coins blocks pairs upper i))

theorem rawSideMark_eq_markedPair (α cap center : ℝ) (coins : c.screenSeed.space)
    (blocks : Fin (c.pairs+c.pairs) → Reports (c.correctionSize-1))
    (pairs : Fin c.pairs → ℝ×ℝ) (upper : Bool) (i : Fin c.pairs) :
    let pair := ScreenGrid.markedPair (c.correctionSize-1) α c.threshold cap (c.rawMarkInputs center coins blocks pairs i)
    c.rawSideMark α cap center coins blocks pairs upper i = if upper then pair.1 else pair.2 := by
  cases upper
  · simp only [rawSideMark,rawMarkSideInput_false,ScreenGrid.markedPair,Bool.false_eq_true,ite_false]
  · simp only [rawSideMark,rawMarkSideInput_true,ScreenGrid.markedPair,ite_true]

end
end V8.RealModel.ScreenReadPlan

