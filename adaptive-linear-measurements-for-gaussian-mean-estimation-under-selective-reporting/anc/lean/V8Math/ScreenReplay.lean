import V8Math.BatchReplayPacking
import V8Math.ScreenBudget

open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace V8.RealModel
noncomputable section

structure ScreenReadPlan (N m : ℕ) where
  pairs : ℕ
  retained : ℕ
  correctionSize : ℕ
  threshold : ℝ
  pairs_fit : pairs ≤ m
  reports_fit : 2*pairs+28*(correctionSize-1) ≤ N

namespace ScreenReadPlan

variable {N m : ℕ} (c : ScreenReadPlan N m)

abbrev candidateCount := c.pairs+28*(c.correctionSize-1)
abbrev input (S : Type) := S × ℕ × SlotMask c.candidateCount × BatchReplay.Answers m

def left (i : Fin c.pairs) : Fin N := ⟨2*i.val,by have := i.isLt; have := c.reports_fit; omega⟩
def right (i : Fin c.pairs) : Fin N := ⟨2*i.val+1,by have := i.isLt; have := c.reports_fit; omega⟩
def correction (i : Fin (28*(c.correctionSize-1))) : Fin N :=
  ⟨2*c.pairs+i.val,by have := i.isLt; have := c.reports_fit; omega⟩

def firstRows (i : Fin m) : Fin N → ℝ :=
  if h : i.val < c.pairs then unitRow (c.left ⟨i.val,h⟩)-unitRow (c.right ⟨i.val,h⟩)
  else 0

def secondRows : BatchReplay.Rows (Fin N) c.candidateCount :=
  Fin.addCases (fun i => unitRow (c.left i)) (fun i => unitRow (c.correction i))

def qualified (y : BatchReplay.Answers m) (i : Fin c.pairs) : Bool :=
  if c.threshold < |y ⟨i.val,i.isLt.trans_le c.pairs_fit⟩| then true else false

theorem qualified_meas : Measurable c.qualified := by
  apply Measurable.of_eval
  intro i
  have h : Measurable (fun y : BatchReplay.Answers m => y ⟨i.val,i.isLt.trans_le c.pairs_fit⟩) :=
    measurable_pi_apply _
  exact Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp h)) measurable_const measurable_const

def secondMaskFromQualification (mask : SlotMask c.pairs) : SlotMask c.candidateCount :=
  let o := slotCount mask
  if c.retained ≤ o ∧ o ≤ m-c.pairs then
    Fin.addCases mask fun i => decide (i.val <
      screenCorrectionBlocks c.pairs m o c.correctionSize*(c.correctionSize-1))
  else fun _ => false

def secondMask (y : BatchReplay.Answers m) : SlotMask c.candidateCount :=
  c.secondMaskFromQualification (c.qualified y)

theorem secondMask_meas : Measurable c.secondMask :=
  (measurable_of_countable c.secondMaskFromQualification).comp c.qualified_meas

private theorem slotCount_sum {k : ℕ} (b : SlotMask k) :
    slotCount b = ∑ i, if b i = true then (1:ℕ) else 0 := by
  change Fintype.card {i // b i = true} = _
  rw [Fintype.card_subtype,Finset.card_filter]

private theorem slotCount_prefix {k b : ℕ} (hb : b ≤ k) :
    slotCount (fun i : Fin k => decide (i.val < b))=b := by
  let f : {i : Fin k // decide (i.val < b) = true} ≃ Fin b :=
    { toFun := fun i => ⟨i.1.val,of_decide_eq_true i.2⟩
      invFun := fun i => ⟨⟨i.val,i.isLt.trans_le hb⟩,decide_eq_true i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [slotCount,Fintype.card_fin] using Fintype.card_congr f

theorem secondMask_count_success (q : SlotMask c.pairs)
    (hq : c.retained ≤ slotCount q ∧ slotCount q ≤ m-c.pairs) :
    slotCount (c.secondMaskFromQualification q) =
      slotCount q+screenCorrectionBlocks c.pairs m (slotCount q) c.correctionSize*(c.correctionSize-1) := by
  let v := screenCorrectionBlocks c.pairs m (slotCount q) c.correctionSize*(c.correctionSize-1)
  have hv : v ≤ 28*(c.correctionSize-1) :=
    Nat.mul_le_mul_right _ (min_le_left _ _)
  have hp := slotCount_prefix hv
  rw [secondMaskFromQualification,ite_eq_left hq,slotCount_sum,Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right,← slotCount_sum]
  exact congrArg (fun u => slotCount q+u) hp

theorem secondMask_fits (y : BatchReplay.Answers m) :
    c.pairs+slotCount (c.secondMask y) ≤ m := by
  let q := c.qualified y
  by_cases h : c.retained ≤ slotCount q ∧ slotCount q ≤ m-c.pairs
  · change c.pairs+slotCount (c.secondMaskFromQualification q) ≤ m
    rw [c.secondMask_count_success q h,← Nat.add_assoc]
    exact screen_query_count c.pairs_fit h.2
  · rw [secondMask,show c.qualified y=q from rfl,secondMaskFromQualification,ite_eq_right h,slotCount_sum]
    simpa using c.pairs_fit

def program (S : Type) [MeasurableSpace S] :
    BatchReplay.Program (Fin N) S (SlotMask c.candidateCount) m where
  initial := fun _ _ => false
  initial_meas := measurable_const
  propose := fun j v =>
    if j = 0 then (c.pairs,c.firstRows,fun _ => false)
    else let a := c.secondMask v.2.2.2
         BatchReplay.packedProposal m a c.secondRows a
  propose_meas := by
    intro j
    by_cases hj : j=0
    · simp only [ite_eq_left hj]
      exact measurable_const
    · simp only [ite_eq_right hj]
      have hA : Measurable (fun v : c.input S => c.secondMask v.2.2.2) :=
        c.secondMask_meas.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
      exact (BatchReplay.packedProposal_meas (Fin N) (SlotMask c.candidateCount) m c.candidateCount).comp
        (hA.prodMk (measurable_const.prodMk hA))

def strategy (seed : QuerySeed) {readout : c.input seed.space → ℝ} (h : Measurable readout) :
    QueryStrategy N m := (c.program seed.space).toStrategy 2 h

theorem strategy_fits (seed : QuerySeed) {readout : c.input seed.space → ℝ} (h : Measurable readout) :
    (c.strategy seed h).Fits 2 := (c.program seed.space).toStrategy_fits 2 h

end ScreenReadPlan
end
end V8.RealModel
