import V8Math.ScreenScanRequest

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace V8.RealModel
noncomputable section
namespace ScanRequest

variable {L A S : Type}

def sequentialIndex (q : ScanRequest L A S) (used : S → ℕ) (u : ℕ → A) (future : List L) (s : S) : S :=
  future.foldl (fun s i => if q.needs i s then q.read i s (u (used s)) else q.skip i s) s

theorem sequential_eq_index (q : ScanRequest L A S) (used : S → ℕ)
    (hSkip : ∀ i s, used (q.skip i s) = used s)
    (hRead : ∀ i s a, used (q.read i s a) = used s+1)
    (u : ℕ → A) (future : List L) {l : ℕ} (hLen : future.length ≤ l) (s : S) :
    q.sequential future s (fun j : Fin l => u (used s+j.val)) =
      q.sequentialIndex used u future s := by
  induction future generalizing l s with
  | nil => rfl
  | cons i xs ih =>
    cases l with
    | zero => simp at hLen
    | succ l =>
      have hL : xs.length ≤ l := by simpa only [List.length_cons,Nat.succ_le_succ_iff] using hLen
      by_cases h : q.needs i s = true
      · rw [sequential,ite_eq_left h,sequentialIndex,List.foldl_cons,ite_eq_left h]
        simp only [Fin.val_zero,Nat.add_zero]
        let s' := q.read i s (u (used s))
        have hh (j : Fin l) : u (used s+j.succ.val) = u (used s'+j.val) := by
          dsimp only [s']
          rw [hRead,Fin.val_succ]
          congr 1
          omega
        simp_rw [hh]
        exact ih hL _
      · rw [sequential,ite_eq_right h,sequentialIndex,List.foldl_cons,ite_eq_right h]
        let s' := q.skip i s
        have hh (j : Fin (l+1)) : u (used s+j.val) = u (used s'+j.val) := by
          rw [show used s' = used s from hSkip _ _]
        simp_rw [hh]
        exact ih (hL.trans l.le_succ) _

theorem sequentialIndex_used_le (q : ScanRequest L A S) (used : S → ℕ)
    (hSkip : ∀ i s, used (q.skip i s) = used s)
    (hRead : ∀ i s a, used (q.read i s a) = used s+1)
    (u : ℕ → A) (future : List L) (s : S) :
    used (q.sequentialIndex used u future s) ≤ used s+future.length := by
  induction future generalizing s with
  | nil => simp [sequentialIndex]
  | cons i xs ih =>
    by_cases h : q.needs i s = true
    · have h0 := ih (q.read i s (u (used s)))
      rw [hRead] at h0
      simpa only [sequentialIndex,List.foldl_cons,ite_eq_left h,List.length_cons,
        Nat.add_right_comm (used s),Nat.add_assoc] using h0
    · have h0 := ih (q.skip i s)
      rw [hSkip] at h0
      have hLen : used s+xs.length ≤ used s+(i::xs).length := by simp
      simpa only [sequentialIndex,List.foldl_cons,ite_eq_right h] using h0.trans hLen

end ScanRequest
end
end V8.RealModel