import V8Math.ScreenCappedPrefix
import V8Math.ScreenFailuresMgf

open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 720000

namespace V8.RealModel.ScreenReadPlan
noncomputable section

theorem immediateCount_add (α : ℝ) (coin : ℕ → ℝ) (a b : ℕ) :
    immediateCount α coin (a+b) =
      immediateCount α coin a + immediateCount α (fun i => coin (a+i)) b := by
  induction b with
  | zero => simp [immediateCount]
  | succ b ih =>
    change immediateCount α coin ((a+b)+1) = _
    rw [immediateCount_succ, ih, immediateCount_succ, Nat.add_assoc]

/-- A finite coin array indexed by naturals on its valid prefix. -/
def coinAt {l : ℕ} (x : Reports l) (i : ℕ) : ℝ :=
  if hi : i < l then x ⟨i,hi⟩ else 0

def coinPrefixCount (α : ℝ) {l : ℕ} (x : Reports l) (j : ℕ) : ℕ :=
  immediateCount α (coinAt x) j

private theorem coinAt_zero {l : ℕ} (x : Reports (l+1)) : coinAt x 0 = x 0 := by
  rw [coinAt,dite_eq_left (Nat.zero_lt_succ l)]
  rfl

private theorem coinAt_tail {l : ℕ} (x : Reports (l+1)) (i : ℕ) :
    coinAt x (1+i) = coinAt (fun j : Fin l => x j.succ) i := by
  by_cases hi : i < l
  · have hi' : 1+i < l+1 := by omega
    rw [coinAt,dite_eq_left hi',coinAt,dite_eq_left hi]
    apply congrArg x
    apply Fin.ext
    change 1+i = i+1
    omega
  · have hi' : ¬ 1+i < l+1 := by omega
    rw [coinAt,dite_eq_right hi',coinAt,dite_eq_right hi]

private theorem coinPrefixCount_succ {l j : ℕ} (α : ℝ) (x : Reports (l+1)) :
    coinPrefixCount α x (j+1) =
      (if x 0 < α then 1 else 0) + coinPrefixCount α (fun i : Fin l => x i.succ) j := by
  unfold coinPrefixCount
  rw [show j+1 = 1+j by omega, immediateCount_add]
  simp only [immediateCount_succ, show immediateCount α (coinAt x) 0 = 0 by simp [immediateCount],
    Nat.zero_add,coinAt_zero]
  congr 1
  exact congrArg (fun f : ℕ → ℝ => immediateCount α f j) (funext fun i => coinAt_tail x i)

theorem coinPrefixCount_le {l : ℕ} (α : ℝ) (x : Reports l) (j : ℕ) :
    coinPrefixCount α x j ≤ j := by
  induction j with
  | zero => simp [coinPrefixCount,immediateCount]
  | succ j ih =>
    unfold coinPrefixCount at ih ⊢
    rw [immediateCount_succ]
    split <;> omega

theorem coinPrefixCount_eq_below {l j : ℕ} (α : ℝ) (x : Reports l) (hj : j ≤ l) :
    coinPrefixCount α x j = Ranks.below (fun i : Fin j => x (Fin.castLEEmb hj i)) α := by
  unfold coinPrefixCount immediateCount Ranks.below
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [coinAt,dite_eq_left (i.isLt.trans_le hj)]
  rfl

/-- A prefix with fewer than the target successes contributes all of its failures. -/
theorem prefix_le_failuresBefore (α : ℝ) {l k j : ℕ} (x : Reports l) (hj : j ≤ l)
    (hk : coinPrefixCount α x j < k) :
    j-coinPrefixCount α x j ≤ ScreenGrid.failuresBefore α k x := by
  induction l generalizing k j with
  | zero =>
    have hj' : j = 0 := by omega
    simp [hj',ScreenGrid.failuresBefore]
  | succ l ih =>
    cases j with
    | zero => simp
    | succ j =>
      cases k with
      | zero => omega
      | succ k =>
        let y := fun i : Fin l => x i.succ
        have hj' : j ≤ l := by omega
        have hc := coinPrefixCount_le α y j
        rw [coinPrefixCount_succ] at hk ⊢
        have hCount : coinPrefixCount α (fun i : Fin l => x i.succ) j = coinPrefixCount α y j := rfl
        rw [hCount] at hk ⊢
        by_cases h : x 0 < α
        · rw [ite_eq_left h] at hk ⊢
          rw [ScreenGrid.failuresBefore,ite_eq_left h]
          have hb := ih y hj' (show coinPrefixCount α y j < k by omega)
          dsimp only [y] at hb ⊢
          omega
        · rw [ite_eq_right h] at hk ⊢
          rw [ScreenGrid.failuresBefore,ite_eq_right h]
          have hb := ih y hj' (show coinPrefixCount α y j < k+1 by omega)
          dsimp only [y] at hb hc ⊢
          omega

/-- The finite failure counter exceeds a cap exactly on the binomial shortage prefix. -/
theorem failuresBefore_gt_iff_shortage (α : ℝ) {l k cap : ℕ} (x : Reports l)
    (h : k+cap ≤ l) :
    cap < ScreenGrid.failuresBefore α k x ↔ coinPrefixCount α x (k+cap) < k := by
  induction l generalizing k cap with
  | zero =>
    have hk : k = 0 := by omega
    simp [hk,ScreenGrid.failuresBefore]
  | succ l ih =>
    cases k with
    | zero => simp [ScreenGrid.failuresBefore]
    | succ k =>
      let y := fun i : Fin l => x i.succ
      by_cases hx : x 0 < α
      · have hj : k+cap ≤ l := by omega
        rw [show k+1+cap = (k+cap)+1 by omega,coinPrefixCount_succ,
          ScreenGrid.failuresBefore,ite_eq_left hx,ite_eq_left hx]
        have hi := ih y hj
        change cap < ScreenGrid.failuresBefore α k y ↔ 1+coinPrefixCount α y (k+cap) < k+1
        omega
      · cases cap with
        | zero =>
          have hj := coinPrefixCount_le α y k
          change 0 < ScreenGrid.failuresBefore α (k+1) x ↔ coinPrefixCount α x (k+1) < k+1
          rw [coinPrefixCount_succ, ScreenGrid.failuresBefore,ite_eq_right hx,ite_eq_right hx]
          change 0 < 1+ScreenGrid.failuresBefore α (k+1) y ↔
            0+coinPrefixCount α y k < k+1
          omega
        | succ cap =>
          have hj : (k+1)+cap ≤ l := by omega
          rw [show k+1+(cap+1) = (k+1+cap)+1 by omega,coinPrefixCount_succ,
            ScreenGrid.failuresBefore,ite_eq_right hx,ite_eq_right hx]
          have hi := ih y hj
          change cap+1 < 1+ScreenGrid.failuresBefore α (k+1) y ↔
            0+coinPrefixCount α y (k+1+cap) < k+1
          omega

end
end V8.RealModel.ScreenReadPlan
