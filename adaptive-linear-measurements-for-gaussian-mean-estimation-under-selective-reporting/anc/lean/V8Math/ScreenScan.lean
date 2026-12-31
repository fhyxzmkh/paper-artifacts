import V8Math.ScreenReplay
import V8Math.OrderEvent

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace V8.RealModel
noncomputable section
namespace ScreenReadPlan

structure ScanState where
  used : ℕ
  retained : ℕ
  total : ℝ
  failed : Bool

def ScanState.begin (used : ℕ) : ScanState := ⟨used,0,0,false⟩

def ScanState.keep (u : ScanState) (v : ℝ) : ScanState :=
  ⟨u.used,u.retained+1,u.total+v,u.failed⟩

def ScanState.consume (u : ScanState) : ScanState :=
  ⟨u.used+1,u.retained,u.total,u.failed⟩

def screenGate (r : ℕ) (α : ℝ) (K : ℕ) : ℝ :=
  min 1 (α*r/(1+(K:ℝ)))

theorem screenGate_ge {r K : ℕ} {α : ℝ} (hK : K < r) (hα : α ∈ Icc 0 1) :
    α ≤ screenGate r α K := by
  refine le_min hα.2 ?_
  apply (le_div_iff₀ (by positivity : (0:ℝ)<1+(K:ℝ))).2
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show 1+K ≤ r by omega)) hα.1

def scanStep (k opening blocks r : ℕ) (α : ℝ) (count : ℕ → ℝ → ℕ)
    (u : ScanState) (i : ℕ) (candidate coin : ℝ) : ScanState :=
  if u.failed = true ∨ k ≤ u.retained ∨ opening ≤ i then u
  else if coin < α then u.keep candidate
  else if u.used < blocks then
    let updated := u.consume
    if coin < screenGate r α (count u.used candidate) then updated.keep candidate else updated
  else ⟨u.used,u.retained,u.total,true⟩

theorem scanStep_retained_le {k opening blocks r : ℕ} {α : ℝ} {count : ℕ → ℝ → ℕ}
    {u : ScanState} (hk : u.retained ≤ k) (i : ℕ) (candidate coin : ℝ) :
    (scanStep k opening blocks r α count u i candidate coin).retained ≤ k := by
  unfold scanStep
  split_ifs with h₀ h₁ h₂ h₃
  · exact hk
  · change u.retained+1 ≤ k
    exact Nat.succ_le_of_lt (lt_of_not_ge (fun h => h₀ (Or.inr (Or.inl h))))
  · change u.retained+1 ≤ k
    exact Nat.succ_le_of_lt (lt_of_not_ge (fun h => h₀ (Or.inr (Or.inl h))))
  · exact hk
  · exact hk

theorem scanStep_used_le {k opening blocks r : ℕ} {α : ℝ} {count : ℕ → ℝ → ℕ}
    {u : ScanState} (hb : u.used ≤ blocks) (i : ℕ) (candidate coin : ℝ) :
    (scanStep k opening blocks r α count u i candidate coin).used ≤ blocks := by
  unfold scanStep
  split_ifs with h₀ h₁ h₂ h₃
  · exact hb
  · exact hb
  · exact Nat.succ_le_of_lt h₂
  · exact Nat.succ_le_of_lt h₂
  · exact hb

def scan (k opening blocks r : ℕ) (α : ℝ) (count : ℕ → ℝ → ℕ)
    (candidate coin : ℕ → ℝ) (start : ScanState) : ℕ → ScanState
  | 0 => start
  | i+1 => scanStep k opening blocks r α count
    (scan k opening blocks r α count candidate coin start i) i (candidate i) (coin i)

theorem scan_limits {k opening blocks r : ℕ} {α : ℝ} {count : ℕ → ℝ → ℕ}
    (candidate coin : ℕ → ℝ) {u : ScanState}
    (hk : u.retained ≤ k) (hb : u.used ≤ blocks) (i : ℕ) :
    let v := scan k opening blocks r α count candidate coin u i
    v.retained ≤ k ∧ v.used ≤ blocks := by
  induction i with
  | zero => exact ⟨hk,hb⟩
  | succ i ih => exact ⟨scanStep_retained_le ih.1 _ _ _,scanStep_used_le ih.2 _ _ _⟩

theorem scanStep_accept_iff {k opening blocks r : ℕ} {α : ℝ} {count : ℕ → ℝ → ℕ}
    {u : ScanState} {i : ℕ} (hf : u.failed = false) (hk : u.retained < k) (hi : i < opening)
    (hb : u.used < blocks) (hα : α ∈ Icc 0 1) {candidate coin : ℝ} (hK : count u.used candidate < r) :
    (scanStep k opening blocks r α count u i candidate coin).retained = u.retained+1 ↔
      coin < screenGate r α (count u.used candidate) := by
  have hg := screenGate_ge hK hα
  have h₀ : ¬ (u.failed = true ∨ k ≤ u.retained ∨ opening ≤ i) := by simp [hf,hk,hi]
  unfold scanStep
  rw [ite_eq_right h₀]
  by_cases hc : coin < α
  · simp [hc,ScanState.keep,hc.trans_le hg]
  · rw [ite_eq_right hc,ite_eq_left hb]
    by_cases h : coin < screenGate r α (count u.used candidate)
    · simp [h,ScanState.keep,ScanState.consume]
    · simp [h,ScanState.consume]

theorem screenGate_probability {r : ℕ} {α : ℝ} (hα : α ∈ Icc 0 1) (K : ℕ) :
    uniformCoin.real (Iio (screenGate r α K)) = screenGate r α K := by
  apply Ranks.coin_prob
  exact ⟨le_min zero_le_one (by have := hα.1; positivity),min_le_left _ _⟩

end ScreenReadPlan
end
end V8.RealModel
