import V8Math.ScreenGridExactEndpoints
import V8Math.ScreenGridAverage
import V8Math.ScreenGridCellsBy
import V8Math.ScreenTruncatedQuantile

open MeasureTheory Set Real
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

def gridMaximum (n : ℕ) : ℝ := 100/(n:ℝ)

theorem gridArgument_last {n : ℕ} (hn : 0 < n) : gridArgument n rowsPerGrid = gridMaximum n := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hJ : (rowsPerGrid:ℝ) ≠ 0 := by norm_num [rowsPerGrid]
  unfold gridArgument gridMaximum cellMassNumerator cellMassDenominator
  push_cast
  field_simp [hn',hJ]

theorem gridArgument_cover {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : u ∈ Ico 0 (gridMaximum n)) :
    ∃ i : Fin rowsPerGrid, u ∈ Ico (gridArgument n i.val) (gridArgument n (i.val+1)) := by
  rw [← gridArgument_last hn] at hu
  exact gridArgument_Ico_cover hu

theorem gridArgument_closed_cover {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : u ∈ Icc 0 (gridMaximum n)) :
    ∃ i : Fin rowsPerGrid, u ∈ Icc (gridArgument n i.val) (gridArgument n (i.val+1)) := by
  rw [← gridArgument_last hn] at hu
  exact gridArgument_Icc_cover (by decide) hu

def boundedGridProfile (n : ℕ) (v : Fin rowsPerGrid → ℝ) (u : ℝ) :=
  if u < 0 then v ⟨0,by decide⟩
  else gridProfile (fun i : Fin rowsPerGrid => gridArgument n i.val)
    (fun i => gridArgument n (i.val+1)) v u

theorem boundedGridProfile_cell {n : ℕ} (hn : 0 < n) (v : Fin rowsPerGrid → ℝ) (i : Fin rowsPerGrid)
    {u : ℝ} (hu : u ∈ Ico (gridArgument n i.val) (gridArgument n (i.val+1))) :
    boundedGridProfile n v u = v i := by
  have h0 : 0 ≤ u := by
    rw [← gridArgument_zero n]
    exact ((gridArgument_strictMono hn).monotone (Nat.zero_le _)).trans hu.1
  rw [boundedGridProfile,ite_eq_right h0.not_gt,gridProfile,Finset.sum_eq_single i]
  · simp [hu]
  · intro j _ hj
    have hJ : j.val ≠ i.val := fun he => hj (Fin.ext he)
    have he : u ∉ Ico (gridArgument n j.val) (gridArgument n (j.val+1)) := by
      intro hh
      rcases lt_or_gt_of_ne hJ with hp|hp
      · exact (hh.2.trans_le ((gridArgument_strictMono hn).monotone hp)).not_ge hu.1
      · exact (hu.2.trans_le ((gridArgument_strictMono hn).monotone hp)).not_ge hh.1
    simp [he]
  · simp

theorem boundedGridProfile_after {n : ℕ} (hn : 0 < n) (v : Fin rowsPerGrid → ℝ) {u : ℝ}
    (hu : gridMaximum n ≤ u) : boundedGridProfile n v u = 0 := by
  have hM : 0 ≤ gridMaximum n := by unfold gridMaximum; positivity
  rw [boundedGridProfile,ite_eq_right (hM.trans hu).not_gt,gridProfile]
  apply Finset.sum_eq_zero
  intro i _
  have hi : gridArgument n (i.val+1) ≤ u := by
    apply (_root_.le_trans ((gridArgument_strictMono hn).monotone i.isLt) _)
    rwa [gridArgument_last hn]
  have he : u ∉ Ico (gridArgument n i.val) (gridArgument n (i.val+1)) := fun h => hi.not_gt h.2
  simp [he]

theorem boundedGridProfile_range {n : ℕ} (hn : 0 < n) {v : Fin rowsPerGrid → ℝ}
    (hv : ∀ i, v i ∈ Icc 0 8) (u : ℝ) : boundedGridProfile n v u ∈ Icc 0 8 := by
  by_cases h : u < 0
  · rw [boundedGridProfile,ite_eq_left h]
    exact hv _
  by_cases hh : u < gridMaximum n
  · obtain ⟨i,hi⟩ := gridArgument_cover hn ⟨le_of_not_gt h,hh⟩
    rw [boundedGridProfile_cell hn v i hi]
    exact hv _
  · rw [boundedGridProfile_after hn v (le_of_not_gt hh)]
    norm_num

theorem boundedGridProfile_antitone {n : ℕ} (hn : 0 < n) {v : Fin rowsPerGrid → ℝ}
    (hv : ∀ i, v i ∈ Icc 0 8) (hm : Antitone v) : Antitone (boundedGridProfile n v) := by
  intro u w huw
  by_cases hW : w < 0
  · rw [boundedGridProfile,ite_eq_left hW,boundedGridProfile,ite_eq_left (huw.trans_lt hW)]
  by_cases hB : w < gridMaximum n
  · obtain ⟨j,hj⟩ := gridArgument_cover hn ⟨le_of_not_gt hW,hB⟩
    rw [boundedGridProfile_cell hn v j hj]
    by_cases hu : u < 0
    · rw [boundedGridProfile,ite_eq_left hu]
      exact hm (by exact Nat.zero_le _)
    obtain ⟨i,hi⟩ := gridArgument_cover hn ⟨le_of_not_gt hu,huw.trans_lt hB⟩
    rw [boundedGridProfile_cell hn v i hi]
    apply hm
    by_contra! h
    exact ((hj.2.trans_le ((gridArgument_strictMono hn).monotone h)).trans_le hi.1).not_ge huw
  · rw [boundedGridProfile_after hn v (le_of_not_gt hB)]
    exact (boundedGridProfile_range hn hv u).1

end ScreenGrid
end
end V8.RealModel