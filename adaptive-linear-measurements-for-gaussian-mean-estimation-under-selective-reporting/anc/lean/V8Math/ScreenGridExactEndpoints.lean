import V8Math.ScreenGridExactCell

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 350000

namespace V8.RealModel.ScreenGrid
noncomputable section

@[simp] theorem gridArgument_zero (N : ℕ) : gridArgument N 0 = 0 := by
  simp [gridArgument,cellMassNumerator]

theorem gridArgument_strictMono {N : ℕ} (hN : 0 < N) : StrictMono (gridArgument N) := by
  have hD : 0 < (cellMassDenominator N:ℝ) :=
    by exact_mod_cast (show 0 < cellMassDenominator N from Nat.mul_pos hN (by decide))
  intro i j hij
  apply div_lt_div_of_pos_right _ hD
  have h : (i:ℝ) < j := by exact_mod_cast hij
  simpa only [cellMassNumerator,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h (by positivity) (by decide : 2 ≠ 0)) (by norm_num : 0 < (100:ℝ))

theorem gridArgument_Ico_cover {N m : ℕ} {x : ℝ}
    (hx : x ∈ Ico (0:ℝ) (gridArgument N m)) :
    ∃ j : Fin m, x ∈ Ico (gridArgument N j.val) (gridArgument N (j.val+1)) := by
  classical
  have h : ∃ t : ℕ, x < gridArgument N t := ⟨m,hx.2⟩
  let j := Nat.find h
  have hj : x < gridArgument N j := Nat.find_spec h
  have hj' : j ≤ m := Nat.find_min' h hx.2
  have hj₁ : 0 < j := by
    by_contra! h₀
    have hEq : j = 0 := by omega
    rw [hEq,gridArgument_zero] at hj
    exact hx.1.not_gt hj
  have hj₀ : j-1 < j := by omega
  refine ⟨⟨j-1,hj₀.trans_le hj'⟩,⟨le_of_not_gt (Nat.find_min h hj₀),?_⟩⟩
  have hEq : j-1+1 = j := by omega
  simpa only [hEq] using hj

theorem gridArgument_Icc_cover {N m : ℕ} (hm : 0 < m) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) (gridArgument N m)) :
    ∃ j : Fin m, x ∈ Icc (gridArgument N j.val) (gridArgument N (j.val+1)) := by
  rcases lt_or_eq_of_le hx.2 with h|h
  · obtain ⟨j,hj⟩ := gridArgument_Ico_cover ⟨hx.1,h⟩
    exact ⟨j,Ico_subset_Icc_self hj⟩
  · subst x
    have hEq : m-1+1 = m := by omega
    exact ⟨⟨m-1,by omega⟩,⟨gridArgument_mono N (Nat.sub_le _ _),by simp [hEq]⟩⟩

theorem gridArgument_cells_disjoint {N m : ℕ} {i j : Fin m} (h : i ≠ j) :
    Disjoint (Ico (gridArgument N i.val) (gridArgument N (i.val+1)))
      (Ico (gridArgument N j.val) (gridArgument N (j.val+1))) := by
  apply disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne h with hij|hij
  · exact hx.2.not_ge ((gridArgument_mono N (Nat.succ_le_of_lt hij)).trans hy.1)
  · exact hy.2.not_ge ((gridArgument_mono N (Nat.succ_le_of_lt hij)).trans hx.1)

end
end V8.RealModel.ScreenGrid
