import V8Math.ScreenRawLabelledModel
import V8Math.ScreenAcceptedAffine

open Set
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 490000

namespace V8.RealModel.ScreenReadPlan
noncomputable section

variable {N m : ℕ} (c : ScreenReadPlan N m)

theorem rawSideMark_at_rank {α cap center : ℝ} (hc : 0 ≤ c.threshold) (hB : 0 ≤ cap)
    (hr : 0 < c.correctionSize) (coins : c.screenSeed.space)
    (blocks : Fin (c.pairs+c.pairs) → Reports (c.correctionSize-1))
    (pairs : Fin c.pairs → ℝ×ℝ)
    (hExtreme : ∀ i, |(pairs i).1-center| ≤ cap ∧ |(pairs i).2-center| ≤ cap)
    (upper : Bool) (i : Fin c.pairs) :
    let q := c.rawLabelledConfig coins pairs
    let score := orientedScore upper center (q.candidate upper i.val)
    c.rawSideMark α cap center coins blocks pairs upper (Tuple.sort (c.rawSortKey upper pairs) i) =
      if i.val < q.opening then (if q.labelledAccept α blocks upper i.val then max 0 score else 0) else 0 := by
  let q := c.rawLabelledConfig coins pairs
  let v := q.candidate upper i.val
  let p := pairs (Tuple.sort (c.rawSortKey upper pairs) i)
  let w := c.rawRankMarkBlock coins blocks upper i
  let sp : ScreenGrid.MarkSample (c.correctionSize-1) :=
    ((orientedScore upper center p.1,orientedScore upper center p.2),
     (fun j => orientedScore upper center (w.1 j),w.2))
  let G := screenGate c.correctionSize α (rawCorrectionCount upper w.1 c.threshold v)
  have hInput : c.rawMarkSideInput center coins blocks pairs upper (Tuple.sort (c.rawSortKey upper pairs) i) = sp :=
    c.rawMarkSideInput_at_rank center coins blocks pairs upper i
  have hCap : max sp.1.1 sp.1.2 ≤ cap := max_le
    (orientedScore_le_of_abs_le upper (hExtreme _).1) (orientedScore_le_of_abs_le upper (hExtreme _).2)
  have hOpen : c.threshold < |p.1-p.2| ↔ i.val < q.opening := by
    simpa only [p,q,rawLabelledConfig,rawEligible,decide_eq_true_eq] using c.rawSortElig_iff upper pairs i
  have hAccept : q.labelledAccept α blocks upper i.val = decide (w.2 < G) := by
    rw [UncappedScan.labelledAccept,dite_eq_left i.isLt]
    rfl
  change c.rawSideMark α cap center coins blocks pairs upper (Tuple.sort (c.rawSortKey upper pairs) i) =
    if i.val < q.opening then
      (if q.labelledAccept α blocks upper i.val then max 0 (orientedScore upper center v) else 0) else 0
  rw [rawSideMark,hInput,ScreenGrid.boundedMarkedMaximum_eq_eligible_gate hc hB sp hCap]
  change (if c.threshold < |orientedScore upper center p.1-orientedScore upper center p.2| ∧
      (fun j => orientedScore upper center (w.1 j),w.2) ∈ ScreenGrid.correctionAcceptance _ α
        (max (orientedScore upper center p.1) (orientedScore upper center p.2)-c.threshold)
      then max 0 (max (orientedScore upper center p.1) (orientedScore upper center p.2)) else 0) = _
  rw [orientedScore_gap]
  by_cases ho : i.val < q.opening
  · have hQual := hOpen.mpr ho
    have hCandidate : v = if upper then max p.1 p.2 else min p.1 p.2 :=
      c.rawCandidate_at_eligible upper pairs i ho
    have hValue : max (orientedScore upper center p.1) (orientedScore upper center p.2) =
        orientedScore upper center v := by rw [hCandidate,orientedScore_max]
    rw [hValue,oriented_correction_acceptance,Nat.sub_add_cancel hr]
    change (if c.threshold < |p.1-p.2| ∧ w.2 < G then max 0 (orientedScore upper center v) else 0) = _
    by_cases ha : w.2 < G <;> simp [ho,hQual,hAccept,ha]
  · have hQual := mt hOpen.mp ho
    simp [ho,hQual]

def rawLabelledTally (α : ℝ) (coins : c.screenSeed.space)
    (blocks : Fin (c.pairs+c.pairs) → Reports (c.correctionSize-1))
    (pairs : Fin c.pairs → ℝ×ℝ) : PairScanTally :=
  ((c.rawLabelledConfig coins pairs).request α).labelled blocks (List.finRange (c.pairs+c.pairs)) (0,(0,0),(0,0))

theorem rawLabelledTally_side_eq_topMarks {α cap center : ℝ} (hα : α ∈ Icc 0 1)
    (hc : 0 ≤ c.threshold) (hB : 0 ≤ cap) (hr : 0 < c.correctionSize) (coins : c.screenSeed.space)
    (blocks : Fin (c.pairs+c.pairs) → Reports (c.correctionSize-1))
    (pairs : Fin c.pairs → ℝ×ℝ)
    (hExtreme : ∀ i, |(pairs i).1-center| ≤ cap ∧ |(pairs i).2-center| ≤ cap) (upper : Bool)
    (hk : c.retained ≤ Ranks.upperCount (c.rawSideMark α cap center coins blocks pairs upper) 0) :
    let u := (c.rawLabelledTally α coins blocks pairs).side upper
    let F := c.rawSideMark α cap center coins blocks pairs upper
    u.1 = c.retained ∧
      (if upper then u.2-(c.retained:ℝ)*center else (c.retained:ℝ)*center-u.2) =
        -Ranks.total c.retained id (fun i => -F i) := by
  let q := c.rawLabelledConfig coins pairs
  let u := (c.rawLabelledTally α coins blocks pairs).side upper
  let F := c.rawSideMark α cap center coins blocks pairs upper
  let p := (acceptedPrefix (q.candidate upper) (q.labelledAccept α blocks upper) q.opening).take q.retained
  let σ := Tuple.sort (c.rawSortKey upper pairs)
  let a : ℝ := if upper then 1 else -1
  let b : ℝ := if upper then -center else center
  have hOpen : q.opening ≤ c.pairs := slotCount_le (c.rawEligible pairs)
  have hCount (u : Bool) (i : Fin c.pairs) :
      q.gateCount u (blocks (sideSlot u i)) (q.candidate u i.val) < c.correctionSize :=
    (rawCorrectionCount_le u _ _ _).trans_lt (by omega)
  have hu : u = (p.length,p.sum) := q.labelled_acceptance α hα blocks hOpen hCount upper
  have ho (x : ℝ) : a*x+b = orientedScore upper center x := by
    cases upper <;> simp [a,b,orientedScore,sub_eq_add_neg]
    ring
  have hs (i j : ℕ) (hij : i ≤ j) (hj : j < q.opening) :
      a*q.candidate upper j+b ≤ a*q.candidate upper i+b := by
    rw [ho,ho]
    exact c.rawCenteredScore_antitone upper pairs center hij (hj.trans_le hOpen)
  have hm (i : Fin c.pairs) : F (σ i) =
      if i.val < q.opening then
        (if q.labelledAccept α blocks upper i.val then max 0 (a*q.candidate upper i.val+b) else 0) else 0 := by
    rw [ho]
    exact c.rawSideMark_at_rank hc hB hr coins blocks pairs hExtreme upper i
  obtain ⟨hSum,hLen⟩ := acceptedPrefix_affine_eq_topMarks hOpen (q.candidate upper) a b
    (q.labelledAccept α blocks upper) σ F hs hm hk
  change a*p.sum+b*(c.retained:ℝ) = -Ranks.total c.retained id (fun i => -F i) at hSum
  change p.length = c.retained at hLen
  change u.1 = c.retained ∧
      (if upper then u.2-(c.retained:ℝ)*center else (c.retained:ℝ)*center-u.2) =
        -Ranks.total c.retained id (fun i => -F i)
  rw [hu]
  refine ⟨hLen,?_⟩
  cases upper <;> simp only [a,b,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_mul] at hSum ⊢ <;>
    linarith only [hSum]

theorem rawLabelledTally_eq_markedMidpoint {α cap center : ℝ} (hα : α ∈ Icc 0 1)
    (hc : 0 ≤ c.threshold) (hB : 0 ≤ cap) (hr : 0 < c.correctionSize)
    (hk : 0 < c.retained) (coins : c.screenSeed.space)
    (blocks : Fin (c.pairs+c.pairs) → Reports (c.correctionSize-1))
    (pairs : Fin c.pairs → ℝ×ℝ)
    (hExtreme : ∀ i, |(pairs i).1-center| ≤ cap ∧ |(pairs i).2-center| ≤ cap)
    (hU : c.retained ≤ Ranks.upperCount (c.rawSideMark α cap center coins blocks pairs true) 0)
    (hL : c.retained ≤ Ranks.upperCount (c.rawSideMark α cap center coins blocks pairs false) 0) :
    let u := (c.rawLabelledTally α coins blocks pairs).side true
    let v := (c.rawLabelledTally α coins blocks pairs).side false
    let F := c.rawSideMark α cap center coins blocks pairs true
    let G := c.rawSideMark α cap center coins blocks pairs false
    u.1 = c.retained ∧ v.1 = c.retained ∧
      (u.2+v.2)/(2*(c.retained:ℝ))-center =
      (-Ranks.average c.retained id (fun i => -F i)+Ranks.average c.retained id (fun i => -G i))/2 := by
  have hU' := c.rawLabelledTally_side_eq_topMarks hα hc hB hr coins blocks pairs hExtreme true hU
  have hL' := c.rawLabelledTally_side_eq_topMarks hα hc hB hr coins blocks pairs hExtreme false hL
  exact ⟨hU'.1,hL'.1,raw_midpoint_eq_topMarkMidpoint hk _ _ hU'.2 hL'.2⟩

end
end V8.RealModel.ScreenReadPlan

