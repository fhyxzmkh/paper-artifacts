import V8Math.ScreenScanOutput

set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace V8.RealModel.ScreenReadPlan
noncomputable section

theorem scanStep_used_mono (k opening blocks r : ℕ) (α : ℝ) (count : ℕ → ℝ → ℕ)
    (u : ScanState) (i : ℕ) (candidate coin : ℝ) :
    u.used ≤ (scanStep k opening blocks r α count u i candidate coin).used := by
  unfold scanStep
  split_ifs <;> simp [ScanState.consume,ScanState.keep]

theorem scan_used_mono (k opening blocks r : ℕ) (α : ℝ) (count : ℕ → ℝ → ℕ)
    (candidate coin : ℕ → ℝ) (start : ScanState) :
    Monotone (fun i => (scan k opening blocks r α count candidate coin start i).used) := by
  apply monotone_nat_of_le_succ
  intro j
  exact scanStep_used_mono k opening blocks r α count _ j (candidate j) (coin j)

theorem scanStep_blocks_eq {k opening low high r : ℕ} (hB : low ≤ high) (α : ℝ)
    (count : ℕ → ℝ → ℕ) (u : ScanState) (i : ℕ) (candidate coin : ℝ)
    (hu : (scanStep k opening high r α count u i candidate coin).used ≤ low) :
    scanStep k opening low r α count u i candidate coin =
      scanStep k opening high r α count u i candidate coin := by
  unfold scanStep at hu ⊢
  split_ifs at hu ⊢ with h₀ h₁ h₂ h₃ h₄
  all_goals first | rfl | (simp only [ScanState.keep,ScanState.consume] at hu; omega)

theorem scan_blocks_eq {k opening low high r : ℕ} (hB : low ≤ high) (α : ℝ)
    (count : ℕ → ℝ → ℕ) (candidate coin : ℕ → ℝ) (start : ScanState)
    (j : ℕ) (hu : (scan k opening high r α count candidate coin start j).used ≤ low) :
    scan k opening low r α count candidate coin start j =
      scan k opening high r α count candidate coin start j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hU := scanStep_used_mono k opening high r α count
      (scan k opening high r α count candidate coin start j) j (candidate j) (coin j)
    have hPrev : (scan k opening high r α count candidate coin start j).used ≤ low :=
      hU.trans hu
    simp only [scan] at hu ⊢
    rw [ih hPrev]
    exact scanStep_blocks_eq hB α count _ j _ _ hu

theorem blocksAvailable_ge {m n O used r : ℕ} (hu : used ≤ 28) (hr : 1 < r)
    (hB : O+(r-1)*used ≤ m-n) : used ≤ min 28 ((m-n-O)/(r-1)) := by
  apply le_min hu
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hr)).2
  rw [mul_comm]
  omega

end
end V8.RealModel.ScreenReadPlan