import WindowAtoms
open MeasureTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 1500000

/-- c j counts thresholds in the first j cells. Empty cells and ties are allowed. -/
structure CellCounts (k m : ℕ) where
  c : ℕ → ℕ
  mono : Monotone c
  start : c 0 = 0
  finish : c k = m
  hk : 0 < k

variable {k m : ℕ} (a : CellCounts k m)

def blockSize (j : ℕ) := a.c (j+1) - a.c j
def pairMass (j r : ℕ) : ℝ :=
  if a.c j ≤ r ∧ r ≤ a.c (j+1) then 1 / ((k:ℝ)*(blockSize a j+1)) else 0
def adjacentMass (r : ℕ) := ∑ j ∈ range k, pairMass a j r

theorem pair_probability (j r : ℕ) (h : a.c j ≤ r ∧ r ≤ a.c (j+1)) :
    pairMass a j r =
      (∫ p in (0:ℝ)..1, bern p (blockSize a j) (hit (r-a.c j))) / k := by
  rw [pairMass,ite_eq_left h,uniform_count _ _ (by unfold blockSize; omega)]
  have hk := a.hk
  field_simp

theorem pair_total (j : ℕ) (hj : j ∈ range k) :
    (∑ r ∈ range (m+1), pairMass a j r) = 1/(k:ℝ) := by
  have hj' := mem_range.mp hj
  have hi : a.c j ≤ a.c (j+1) := a.mono (Nat.le_succ j)
  have hu : a.c (j+1) ≤ m := (a.mono (show j+1 ≤ k from hj')).trans_eq a.finish
  have he : (range (m+1)).filter (fun r => a.c j ≤ r ∧ r ≤ a.c (j+1)) =
      Icc (a.c j) (a.c (j+1)) := by
    ext r
    simp only [mem_filter,mem_range,mem_Icc]
    omega
  unfold pairMass
  rw [← sum_filter,he,sum_const,Nat.card_Icc,nsmul_eq_mul,
    show a.c (j+1)+1-a.c j = blockSize a j + 1 by unfold blockSize; omega,
    Nat.cast_add_one]
  have hk := a.hk
  field_simp

theorem adjacent_total :
    (∑ r ∈ range (m+1), adjacentMass a r) = 1 := by
  unfold adjacentMass
  rw [sum_comm,sum_congr rfl (fun j hj => pair_total a j hj),sum_const,card_range,nsmul_eq_mul]
  have hk := a.hk
  field_simp

theorem pair_nonneg (j r : ℕ) : 0 ≤ pairMass a j r := by
  unfold pairMass
  split <;> positivity

theorem adjacent_nonneg (r : ℕ) : 0 ≤ adjacentMass a r :=
  sum_nonneg (fun j _ => pair_nonneg a j r)

theorem cell_crossing (r : ℕ) (hr : r < m) :
    ∃ j ∈ range k, a.c j ≤ r ∧ r < a.c (j+1) := by
  have h : ∀ n, r < a.c n → ∃ j ∈ range n, a.c j ≤ r ∧ r < a.c (j+1) := by
    intro n
    induction n with
    | zero => simp [a.start]
    | succ n ih =>
      intro hh
      by_cases hn : r < a.c n
      · obtain ⟨j,hj,hc⟩ := ih hn
        exact ⟨j,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hj)),hc⟩
      exact ⟨n,mem_range.mpr (Nat.lt_succ_self _),le_of_not_gt hn,hh⟩
  exact h k (by rw [a.finish]; exact hr)

/-- Pick the cell of rank min(r+1,m) with ranks starting at one. -/
def chosenCell (r : ℕ) : ℕ :=
  if h : min r (m-1) < m then Classical.choose (cell_crossing a _ h) else 0

theorem chosen_bounds (r : ℕ) (hr : r ≤ m) :
    chosenCell a r ∈ range k ∧ a.c (chosenCell a r) ≤ r ∧ r ≤ a.c (chosenCell a r+1) := by
  unfold chosenCell
  split
  next h =>
    obtain ⟨hj,hl,hu⟩ := Classical.choose_spec (cell_crossing a _ h)
    exact ⟨hj,by omega,by omega⟩
  next h =>
    have h0 := a.start
    exact ⟨mem_range.mpr a.hk,by omega,by omega⟩

def selectedMass (r : ℕ) := pairMass a (chosenCell a r) r

theorem selected_formula (r : ℕ) (hr : r ≤ m) :
    selectedMass a r = 1 / ((k:ℝ)*(blockSize a (chosenCell a r)+1)) := by
  exact ite_eq_left (chosen_bounds a r hr).2

theorem selected_positive (r : ℕ) (hr : r ≤ m) : 0 < selectedMass a r := by
  rw [selected_formula a r hr]
  have hk := a.hk
  positivity

theorem selected_le (r : ℕ) (hr : r ≤ m) : selectedMass a r ≤ adjacentMass a r :=
  single_le_sum (f:=fun j => pairMass a j r) (fun j _ => pair_nonneg a j r)
    (chosen_bounds a r hr).1

end Dropout

#print axioms Dropout.pair_probability
#print axioms Dropout.pair_total
#print axioms Dropout.adjacent_total
#print axioms Dropout.pair_nonneg
#print axioms Dropout.adjacent_nonneg
#print axioms Dropout.cell_crossing
#print axioms Dropout.chosen_bounds
#print axioms Dropout.selected_formula
#print axioms Dropout.selected_positive
#print axioms Dropout.selected_le
