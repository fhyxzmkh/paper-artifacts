import V8Math.ScreenUncappedScan
import V8Math.ScreenAcceptedRanks

open Set
set_option autoImplicit false
set_option maxHeartbeats 480000

namespace V8.RealModel.ScreenReadPlan
noncomputable section

def sideSlot {n : ℕ} (upper : Bool) (i : Fin n) : Fin (n+n) :=
  if upper then Fin.castAdd n i else Fin.natAdd n i

@[simp] theorem sideSlot_upper {n : ℕ} (upper : Bool) (i : Fin n) :
    slotUpper (sideSlot upper i) = upper := by
  cases upper
  · simp [sideSlot,slotUpper]
  · simp [sideSlot,slotUpper,i.isLt]

@[simp] theorem sideSlot_rank {n : ℕ} (upper : Bool) (i : Fin n) :
    slotRank (sideSlot upper i) = i.val := by
  rw [slotRank,sideSlot_upper]
  cases upper <;> simp [sideSlot]

def sideSlots {n : ℕ} (upper : Bool) (j : ℕ) (hj : j ≤ n) : List (Fin (n+n)) :=
  List.ofFn fun i : Fin j => sideSlot upper (Fin.castLE hj i)

theorem sideSlots_succ {n j : ℕ} (upper : Bool) (hj : j+1 ≤ n) :
    sideSlots upper (j+1) hj =
      sideSlots upper j (j.le_succ.trans hj) ++ [sideSlot upper ⟨j,hj⟩] := by
  unfold sideSlots
  rw [List.ofFn_succ_last]
  rfl

theorem sideSlots_full (n : ℕ) :
    sideSlots true n le_rfl ++ sideSlots false n le_rfl = List.finRange (n+n) := by
  apply List.ext_getElem
  · simp [sideSlots]
  · intro i hi hj
    simp only [sideSlots,List.getElem_append,List.length_ofFn,List.getElem_ofFn,List.getElem_finRange]
    split_ifs with h
    · apply Fin.ext
      simp [sideSlot]
    · apply Fin.ext
      change n+(i-n) = i
      omega

variable {n r : ℕ} (c : UncappedScan n r)

def UncappedScan.labelledAccept (α : ℝ) (sample : Fin (n+n) → Reports (r-1))
    (upper : Bool) (j : ℕ) : Bool :=
  if hj : j < n then
    decide (c.coin upper j < screenGate r α
      (c.gateCount upper (sample (sideSlot upper ⟨j,hj⟩)) (c.candidate upper j)))
  else false

private def UncappedScan.labelledStep (α : ℝ) (sample : Fin (n+n) → Reports (r-1))
    (i : Fin (n+n)) (u : PairScanTally) : PairScanTally :=
  if (c.request α).needs i u then (c.request α).read i u (sample i) else (c.request α).skip i u

private theorem UncappedScan.labelledStep_other (α : ℝ) (sample : Fin (n+n) → Reports (r-1))
    (upper : Bool) (i : Fin n) (u : PairScanTally) :
    (c.labelledStep α sample (sideSlot upper i) u).side (!upper) = u.side (!upper) := by
  unfold UncappedScan.labelledStep
  split_ifs
  · unfold UncappedScan.request
    simp only [sideSlot_upper]
    split_ifs
    · rw [PairScanTally.keep_other]
      rfl
    · rfl
  · unfold UncappedScan.request
    simp only [sideSlot_upper]
    split_ifs
    · exact PairScanTally.keep_other _ _ _
    · rfl

private theorem UncappedScan.labelledStep_side (α : ℝ) (hα : α ∈ Icc 0 1)
    (sample : Fin (n+n) → Reports (r-1)) (upper : Bool) (i : Fin n) (u : PairScanTally)
    (hCount : c.gateCount upper (sample (sideSlot upper i)) (c.candidate upper i.val) < r) :
    let p := u.side upper
    let allowed := if i.val < c.opening then c.labelledAccept α sample upper i.val else false
    (c.labelledStep α sample (sideSlot upper i) u).side upper =
      if p.1 < c.retained ∧ allowed = true then (p.1+1,p.2+c.candidate upper i.val) else p := by
  let z := c.candidate upper i.val
  let a := c.coin upper i.val
  let g := screenGate r α (c.gateCount upper (sample (sideSlot upper i)) z)
  let p := u.side upper
  let allowed := if i.val < c.opening then c.labelledAccept α sample upper i.val else false
  change (c.labelledStep α sample (sideSlot upper i) u).side upper =
      if p.1 < c.retained ∧ allowed = true then (p.1+1,p.2+z) else p
  have hV : c.slotCandidate (sideSlot upper i) = z := by
    simp only [UncappedScan.slotCandidate,sideSlot_rank,sideSlot_upper,z]
  have hCoin : c.slotCoin (sideSlot upper i) = a := by
    simp only [UncappedScan.slotCoin,sideSlot_rank,sideSlot_upper,a]
  have hActive : c.active (sideSlot upper i) u ↔ i.val < c.opening ∧ p.1 < c.retained := by
    simp only [UncappedScan.active,sideSlot_upper,sideSlot_rank,p]
  have hAccept : c.labelledAccept α sample upper i.val = decide (a < g) := by
    simp only [UncappedScan.labelledAccept,dite_eq_left i.isLt,a,g,z]
  by_cases hA : c.active (sideSlot upper i) u
  · have hAO := hActive.mp hA
    have hAllow : allowed = decide (a < g) := by simp only [allowed,ite_eq_left hAO.1,hAccept]
    by_cases ha : a < α
    · have hlt : a < g := ha.trans_le (screenGate_ge hCount hα)
      simp only [UncappedScan.labelledStep,UncappedScan.request,hA,hCoin,hV,hAllow,hAO.2,
        not_le.mpr ha,and_false,ite_false,sideSlot_upper,ite_true,
        decide_eq_true_eq, hlt,and_self,PairScanTally.keep_same,p]
    · have ha' : α ≤ a := le_of_not_gt ha
      simp only [UncappedScan.labelledStep,UncappedScan.request,hA,hCoin,hV,hAllow,hAO.2,
        ha',decide_true,ite_true,sideSlot_upper,decide_eq_true_eq,true_and]
      change (if a < g then u.consume.keep upper z else u.consume).side upper =
        if a < g then (p.1+1,p.2+z) else p
      split_ifs
      · rw [PairScanTally.keep_same]; rfl
      · rfl
  · have hStop : ¬(p.1 < c.retained ∧ allowed = true) := by
      intro hT
      have hO : i.val < c.opening := by
        by_contra hF
        exact (show False by simpa only [allowed,ite_eq_right hF,Bool.false_eq_true] using hT.2)
      exact hA (hActive.mpr ⟨hO,hT.1⟩)
    simp only [UncappedScan.labelledStep,UncappedScan.request,hA,false_and,decide_false,
      Bool.false_eq_true,ite_false,ite_eq_right hStop,p]

private theorem UncappedScan.labelled_side_prefix (α : ℝ) (hα : α ∈ Icc 0 1)
    (sample : Fin (n+n) → Reports (r-1)) (upper : Bool) (j : ℕ) (hj : j ≤ n)
    (u : PairScanTally) (hu : u.side upper = (0,0))
    (hCount : ∀ i : Fin n, c.gateCount upper (sample (sideSlot upper i)) (c.candidate upper i.val) < r) :
    let q := (c.request α).labelled sample (sideSlots upper j hj) u
    let p := (acceptedPrefix (c.candidate upper)
      (fun i => if i < c.opening then c.labelledAccept α sample upper i else false) j).take c.retained
    q.side upper = (p.length,p.sum) ∧ q.side (!upper) = u.side (!upper) := by
  induction j with
  | zero =>
    simp only [sideSlots,List.ofFn_zero,ScanRequest.labelled,List.foldl_nil,acceptedPrefix,List.take_nil,
      List.length_nil,List.sum_nil,hu,and_self]
  | succ j ih =>
    let q := c.request α
    let i : Fin n := ⟨j,hj⟩
    let W := q.labelled sample (sideSlots upper j (j.le_succ.trans hj)) u
    let accept (i : ℕ) := if i < c.opening then c.labelledAccept α sample upper i else false
    let p := (acceptedPrefix (c.candidate upper) accept j).take c.retained
    have hPrev : W.side upper = (p.length,p.sum) ∧ W.side (!upper) = u.side (!upper) :=
      ih (j.le_succ.trans hj)
    have hNew : q.labelled sample (sideSlots upper (j+1) hj) u =
        c.labelledStep α sample (sideSlot upper i) W := by
      rw [sideSlots_succ,ScanRequest.labelled,List.foldl_append]
      rfl
    rw [hNew]
    constructor
    · have hSame := c.labelledStep_side α hα sample upper i W (hCount i)
      change (c.labelledStep α sample (sideSlot upper i) W).side upper =
        if (W.side upper).1 < c.retained ∧ accept j = true then
          ((W.side upper).1+1,(W.side upper).2+c.candidate upper j) else W.side upper at hSame
      rw [hSame,hPrev.1,acceptedPrefix_take_succ]
      change (if p.length < c.retained ∧ accept j = true then (p.length+1,p.sum+c.candidate upper j)
        else (p.length,p.sum)) =
        ((if p.length < c.retained ∧ accept j = true then p++[c.candidate upper j] else p).length,
          (if p.length < c.retained ∧ accept j = true then p++[c.candidate upper j] else p).sum)
      split_ifs <;> simp
    · rw [c.labelledStep_other,hPrev.2]

theorem UncappedScan.labelled_acceptance (α : ℝ) (hα : α ∈ Icc 0 1)
    (sample : Fin (n+n) → Reports (r-1)) (hOpen : c.opening ≤ n)
    (hCount : ∀ upper (i : Fin n), c.gateCount upper (sample (sideSlot upper i)) (c.candidate upper i.val) < r) :
    let q := (c.request α).labelled sample (List.finRange (n+n)) (0,(0,0),(0,0))
    ∀ upper, let p := (acceptedPrefix (c.candidate upper) (c.labelledAccept α sample upper)
      c.opening).take c.retained
    q.side upper = (p.length,p.sum) := by
  let q := c.request α
  let u₀ : PairScanTally := (0,(0,0),(0,0))
  let u₁ := q.labelled sample (sideSlots true n le_rfl) u₀
  let u₂ := q.labelled sample (sideSlots false n le_rfl) u₁
  have h₁ := c.labelled_side_prefix α hα sample true n le_rfl u₀ rfl (hCount true)
  rw [acceptedPrefix_gate,min_eq_left hOpen] at h₁
  have hLow : u₁.side false = (0,0) := h₁.2
  have h₂ := c.labelled_side_prefix α hα sample false n le_rfl u₁ hLow (hCount false)
  rw [acceptedPrefix_gate,min_eq_left hOpen] at h₂
  have he : (c.request α).labelled sample (List.finRange (n+n)) u₀ = u₂ := by
    rw [← sideSlots_full]
    simp only [q,u₁,u₂,ScanRequest.labelled,List.foldl_append]
  dsimp only
  intro upper
  change ((c.request α).labelled sample (List.finRange (n+n)) u₀).side upper = _
  rw [he]
  cases upper
  · exact h₂.1
  · exact h₂.2.trans h₁.1

end
end V8.RealModel.ScreenReadPlan
