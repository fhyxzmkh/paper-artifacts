import V8Math.ScreenAcceptedPrefix
import V8Math.TreeTailIntegral
import Mathlib.Data.List.FinRange

open Set
set_option autoImplicit false
set_option maxHeartbeats 455000

namespace V8.RealModel.ScreenReadPlan
noncomputable section

def positiveScore (x : ℝ) : Bool := decide (0 < x)

theorem acceptedPrefix_map (φ : ℝ → ℝ) (score : ℕ → ℝ) (accept : ℕ → Bool) (n : ℕ) :
    (acceptedPrefix score accept n).map φ = acceptedPrefix (φ ∘ score) accept n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [acceptedPrefix,acceptedPrefix,List.map_append,ih]
    by_cases h : accept n = true <;> simp [h]

theorem acceptedPrefix_mem_origin {score : ℕ → ℝ} {accept : ℕ → Bool} {n : ℕ} {v : ℝ}
    (hv : v ∈ acceptedPrefix score accept n) :
    ∃ i < n, accept i = true ∧ v = score i := by
  induction n with
  | zero => simp [acceptedPrefix] at hv
  | succ n ih =>
    rw [acceptedPrefix,List.mem_append] at hv
    rcases hv with hv|hv
    · obtain ⟨i,hi,ha,hv⟩ := ih hv
      exact ⟨i,hi.trans n.lt_succ_self,ha,hv⟩
    · by_cases ha : accept n = true
      · exact ⟨n,n.lt_succ_self,ha,by simpa [ha] using hv⟩
      · simp [ha] at hv

theorem acceptedPrefix_pairwise {score : ℕ → ℝ} (accept : ℕ → Bool) (n : ℕ)
    (hS : ∀ i j, i ≤ j → j < n → score j ≤ score i) :
    (acceptedPrefix score accept n).Pairwise (fun x y => y ≤ x) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    have hPrev := ih (fun i j hij hj => hS i j hij (hj.trans n.lt_succ_self))
    by_cases ha : accept n = true
    · rw [acceptedPrefix,ite_eq_left ha,List.pairwise_append]
      refine ⟨hPrev,by simp,?_⟩
      intro x hx y hy
      obtain ⟨i,hi,_,hx'⟩ := acceptedPrefix_mem_origin hx
      have hy' : y = score n := by simpa using hy
      rw [hx',hy']
      exact hS i n hi.le n.lt_succ_self
    · simpa [acceptedPrefix,ha] using hPrev

theorem acceptedPrefix_gate (score : ℕ → ℝ) (accept : ℕ → Bool) (opened n : ℕ) :
    acceptedPrefix score (fun i => if i < opened then accept i else false) n =
      acceptedPrefix score accept (min opened n) := by
  induction n with
  | zero => simp [acceptedPrefix]
  | succ n ih =>
    by_cases h : n < opened
    · have h₁ : min opened n = n := min_eq_right h.le
      have h₂ : min opened (n+1) = n+1 := min_eq_right (Nat.succ_le_of_lt h)
      rw [acceptedPrefix,ih,h₁,h₂,acceptedPrefix,ite_eq_left h]
    · have h₁ : min opened n = opened := min_eq_left (le_of_not_gt h)
      have h₂ : min opened (n+1) = opened := min_eq_left ((le_of_not_gt h).trans n.le_succ)
      rw [acceptedPrefix,ih,h₁,h₂]
      simp [h]

theorem acceptedPrefix_positive_marks (score : ℕ → ℝ) (accept : ℕ → Bool) (n : ℕ) :
    (acceptedPrefix score accept n).filter positiveScore =
      (List.ofFn (fun i : Fin n => if accept i.val then max 0 (score i.val) else 0)).filter positiveScore := by
  induction n with
  | zero => simp [acceptedPrefix]
  | succ n ih =>
    rw [acceptedPrefix,List.ofFn_succ_last,List.filter_append,List.filter_append]
    change (acceptedPrefix score accept n).filter positiveScore ++ _ =
      (List.ofFn (fun i : Fin n => if accept i.val then max 0 (score i.val) else 0)).filter positiveScore ++ _
    rw [ih]
    by_cases h : accept n = true
    · by_cases hx : 0 ≤ score n
      · simp [h,max_eq_right hx]
      · have hh : ¬ 0 < score n := (lt_of_not_ge hx).not_gt
        simp [h,max_eq_left (le_of_not_ge hx),positiveScore,hh]
    · simp [h,positiveScore]

private theorem take_eq_take_positive {k : ℕ} {xs : List ℝ}
    (hs : xs.Pairwise (fun x y => y ≤ x)) (hk : k ≤ (xs.filter positiveScore).length) :
    xs.take k = (xs.filter positiveScore).take k := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    rcases k with _|k
    · simp
    rw [List.pairwise_cons] at hs
    by_cases hx : 0 < x
    · have hTrue : positiveScore x := by simp [positiveScore,hx]
      rw [List.filter_cons_of_pos hTrue,List.take_succ_cons,List.take_succ_cons]
      rw [List.filter_cons_of_pos hTrue,List.length_cons] at hk
      exact congrArg (x :: ·) (ih hs.2 (Nat.le_of_succ_le_succ hk))
    · have hFalse : ¬positiveScore x := by simpa [positiveScore] using hx
      have hz : xs.filter positiveScore = [] := List.filter_eq_nil_iff.mpr
        (fun y hy => by simpa [positiveScore] using not_lt.mpr ((hs.1 y hy).trans (le_of_not_gt hx)))
      rw [List.filter_cons_of_neg hFalse,hz,List.length_nil] at hk
      omega

private theorem ofFn_positive_length {n : ℕ} (v : Reports n) :
    ((List.ofFn v).filter positiveScore).length = Ranks.upperCount v 0 := by
  induction n with
  | zero => simp [Ranks.upperCount_eq]
  | succ n ih =>
    rw [List.ofFn_succ,Ranks.upperCount_eq,Fin.sum_univ_succ]
    have h := ih (fun i => v i.succ)
    rw [Ranks.upperCount_eq] at h
    by_cases hP : 0 < v 0
    · have hTrue : positiveScore (v 0) := by simp [positiveScore,hP]
      rw [List.filter_cons_of_pos hTrue,List.length_cons,ite_eq_left hP,h]
      omega
    · have hFalse : ¬positiveScore (v 0) := by simp [positiveScore,hP]
      rw [List.filter_cons_of_neg hFalse,ite_eq_right hP,zero_add,h]

private theorem ofFn_take_sum {n : ℕ} (v : Reports n) (k : ℕ) :
    ((List.ofFn v).take k).sum = ∑ i : Fin n, Ranks.entry k i*v i := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rcases k with _|k
    · simp [Ranks.entry]
    · rw [List.ofFn_succ,List.take_succ_cons,List.sum_cons,Fin.sum_univ_succ,ih]
      have h₀ : Ranks.entry (k+1) (0 : Fin (n+1)) = 1 := by simp [Ranks.entry]
      have h (i : Fin n) : Ranks.entry (k+1) i.succ = Ranks.entry k i := by
        simp only [Ranks.entry,Fin.val_succ,Nat.add_lt_add_iff_right]
      simp only [h₀,one_mul,h]

theorem ofFn_upperOrder_sum {n : ℕ} (v : Reports n) (k : ℕ) :
    ((List.ofFn (fun i => Ranks.upperOrder i v)).take k).sum =
      -Ranks.total k id (fun i => -v i) := by
  rw [ofFn_take_sum]
  simp only [Ranks.upperOrder,Ranks.total,id_eq,mul_neg,Finset.sum_neg_distrib]

theorem acceptedPrefix_eq_topMarks {n opened k : ℕ} (hOpen : opened ≤ n)
    (score : ℕ → ℝ) (accept : ℕ → Bool) (σ : Equiv.Perm (Fin n)) (mark : Reports n)
    (hs : ∀ i j, i ≤ j → j < opened → score j ≤ score i)
    (hm : ∀ i : Fin n, mark (σ i) =
      if i.val < opened then (if accept i.val then max 0 (score i.val) else 0) else 0)
    (hk : k ≤ Ranks.upperCount mark 0) :
    (acceptedPrefix score accept opened).take k =
      (List.ofFn (fun i => Ranks.upperOrder i mark)).take k ∧
      ((acceptedPrefix score accept opened).take k).length = k := by
  let accept' (i : ℕ) := if i < opened then accept i else false
  let X := acceptedPrefix score accept opened
  let Y := List.ofFn (fun i => Ranks.upperOrder i mark)
  have hX : X.Pairwise (fun x y => y ≤ x) := acceptedPrefix_pairwise accept opened hs
  have hY : Y.Pairwise (fun x y => y ≤ x) := by
    unfold Y
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    unfold Ranks.upperOrder
    exact neg_le_neg (Ranks.order_mono (fun i => -mark i) (show (⟨i,by simpa using hi⟩:Fin n) ≤
      ⟨j,by simpa using hj⟩ from hij.le))
  have hGate : acceptedPrefix score accept' n = X := by
    rw [acceptedPrefix_gate,min_eq_left hOpen]
  have hTag : (fun i : Fin n => if accept' i.val then max 0 (score i.val) else 0) = mark ∘ σ := by
    funext i
    dsimp only [Function.comp_apply]
    rw [hm i]
    by_cases h : i.val < opened <;> simp [accept',h]
  have eX : X.filter positiveScore = (List.ofFn (mark ∘ σ)).filter positiveScore := by
    have e := acceptedPrefix_positive_marks score accept' n
    rwa [hGate,hTag] at e
  let τ := Tuple.sort (fun i => -mark i)
  have eY : Y = List.ofFn (mark ∘ τ) := by
    unfold Y
    congr 1
    funext i
    simp [Ranks.upperOrder,Ranks.order,τ]
  have hPerm : (X.filter positiveScore).Perm (Y.filter positiveScore) := by
    rw [eX,eY]
    exact ((σ.ofFn_comp_perm mark).trans ((τ.ofFn_comp_perm mark).symm)).filter positiveScore
  have e : X.filter positiveScore = Y.filter positiveScore :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => le_antisymm h₂ h₁)
      (List.Pairwise.filter positiveScore hX) (List.Pairwise.filter positiveScore hY) hPerm
  have hK : k ≤ (X.filter positiveScore).length := by
    rw [eX,(List.Perm.length_eq ((σ.ofFn_comp_perm mark).filter positiveScore)),ofFn_positive_length]
    exact hk
  have hKY : k ≤ (Y.filter positiveScore).length := e ▸ hK
  have hTake : X.take k = Y.take k :=
    (take_eq_take_positive hX hK).trans ((congrArg (List.take k) e).trans (take_eq_take_positive hY hKY).symm)
  refine ⟨hTake,?_⟩
  rw [take_eq_take_positive hX hK,List.length_take,min_eq_left hK]

theorem acceptedPrefix_sum_eq_topMarks {n opened k : ℕ} (hOpen : opened ≤ n)
    (score : ℕ → ℝ) (accept : ℕ → Bool) (σ : Equiv.Perm (Fin n)) (mark : Reports n)
    (hs : ∀ i j, i ≤ j → j < opened → score j ≤ score i)
    (hm : ∀ i : Fin n, mark (σ i) =
      if i.val < opened then (if accept i.val then max 0 (score i.val) else 0) else 0)
    (hk : k ≤ Ranks.upperCount mark 0) :
    ((acceptedPrefix score accept opened).take k).sum = -Ranks.total k id (fun i => -mark i) ∧
      ((acceptedPrefix score accept opened).take k).length = k := by
  obtain ⟨e,hLen⟩ := acceptedPrefix_eq_topMarks hOpen score accept σ mark hs hm hk
  exact ⟨(congrArg List.sum e).trans (ofFn_upperOrder_sum mark k),hLen⟩

end
end V8.RealModel.ScreenReadPlan
