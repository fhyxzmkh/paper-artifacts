import V8Math.ScreenScanCap

open Set
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace V8.RealModel.ScreenReadPlan
noncomputable section

/-- Visible acceptance history of a side of the uncapped scan. -/
def acceptedPrefix (candidate : ℕ → ℝ) (accept : ℕ → Bool) : ℕ → List ℝ
  | 0 => []
  | i+1 => acceptedPrefix candidate accept i ++ if accept i then [candidate i] else []

theorem acceptedPrefix_take_succ (candidate : ℕ → ℝ) (accept : ℕ → Bool) (k i : ℕ) :
    (acceptedPrefix candidate accept (i+1)).take k =
      let p := (acceptedPrefix candidate accept i).take k
      if p.length < k ∧ accept i = true then p ++ [candidate i] else p := by
  let w := acceptedPrefix candidate accept i
  by_cases hi : accept i = true
  · rw [acceptedPrefix,ite_eq_left hi,List.take_append]
    change w.take k ++ [candidate i].take (k-w.length) = _
    change w.take k ++ [candidate i].take (k-w.length) =
      if (w.take k).length < k ∧ accept i = true then w.take k ++ [candidate i] else w.take k
    rw [List.length_take]
    by_cases hw : w.length < k
    · have hOne : 1 ≤ k-w.length := by omega
      simp [hw,hi,List.take_of_length_le (l:=[candidate i]) (by simpa using hOne)]
    · have he : k-w.length=0 := by omega
      simp [he,hi,Nat.min_eq_left (le_of_not_gt hw)]
  · have hi' : accept i = false := Bool.eq_false_of_not_eq_true hi
    simp [acceptedPrefix,hi']

theorem scan_uncapped_acceptance {k opening blocks r : ℕ} {α : ℝ}
    (hα : α ∈ Icc 0 1) (count : ℕ → ℝ → ℕ) (candidate coin : ℕ → ℝ)
    (accept : ℕ → Bool) (j u₀ : ℕ) (hj : j ≤ opening) (hb : u₀+j ≤ blocks)
    (hCount : ∀ q x, count q x < r)
    (hGate : ∀ i < j, ∀ q ≤ u₀+i,
      coin i < screenGate r α (count q (candidate i)) ↔ accept i = true) :
    let u := scan k opening blocks r α count candidate coin (ScanState.begin u₀) j
    let p := (acceptedPrefix candidate accept j).take k
    u.failed = false ∧ u.used ≤ u₀+j ∧ u.retained = p.length ∧ u.total = p.sum := by
  induction j with
  | zero => simp [scan,ScanState.begin,acceptedPrefix]
  | succ j ih =>
    have hj' : j ≤ opening := j.le_succ.trans hj
    have hb' : u₀+j ≤ blocks := by omega
    have h₀ := ih hj' hb' (fun i hi => hGate i (hi.trans j.lt_succ_self))
    let u := scan k opening blocks r α count candidate coin (ScanState.begin u₀) j
    let p := (acceptedPrefix candidate accept j).take k
    change u.failed=false ∧ u.used ≤ u₀+j ∧ u.retained=p.length ∧ u.total=p.sum at h₀
    obtain ⟨huF,huU,huN,huT⟩ := h₀
    have huP : p.length ≤ k := by simp [p,List.length_take]
    have hJ : j < opening := by omega
    have huB : u.used < blocks := by omega
    have hG := hGate j j.lt_succ_self u.used huU
    have hI : coin j < α → accept j = true := fun h => hG.mp (h.trans_le (screenGate_ge (hCount _ _) hα))
    simp only [scan,acceptedPrefix_take_succ]
    change let w := scanStep k opening blocks r α count u j (candidate j) (coin j)
      let v := if p.length < k ∧ accept j = true then p ++ [candidate j] else p
      w.failed=false ∧ w.used ≤ u₀+(j+1) ∧ w.retained=v.length ∧ w.total=v.sum
    dsimp only
    by_cases hK : u.retained < k
    · have h' : ¬(u.failed = true ∨ k ≤ u.retained ∨ opening ≤ j) := by simp [huF,hK,hJ]
      have hp : p.length < k := huN ▸ hK
      rw [scanStep,ite_eq_right h']
      by_cases hC : coin j < α
      · simp [hC,hp,hI hC,ScanState.keep,huF,huN,huT]
        omega
      · rw [ite_eq_right hC,ite_eq_left huB]
        by_cases hA : accept j = true
        · simp [hG.mpr hA,hp,hA,ScanState.keep,ScanState.consume,huF,huN,huT]
          omega
        · have h₂ : ¬ coin j < screenGate r α (count u.used (candidate j)) := fun h => hA (hG.mp h)
          simp [h₂,hA,ScanState.consume,huF,huN,huT]
          omega
    · have h' : u.failed = true ∨ k ≤ u.retained ∨ opening ≤ j := Or.inr (Or.inl (le_of_not_gt hK))
      have hp : ¬ p.length < k := huN ▸ hK
      rw [scanStep,ite_eq_left h',ite_eq_right (fun h => hp h.1)]
      exact ⟨huF,by omega,huN,huT⟩

end
end V8.RealModel.ScreenReadPlan