import V8Math.BandPanelTable
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace V8.RealModel

/-- Overlapping adjacent risk intervals cover every target between the outer endpoints. -/
theorem band_interval_cover {first last : BandTableRow} {rest : List BandTableRow}
    (hChain : (first :: (rest ++ [last])).IsChain BandTableRow.Adjacent)
    {target : ℝ} (hStart : (first.upperMillionths:ℝ) ≤ target)
    (hEnd : target ≤ (last.lowerMillionths:ℝ)) :
    ∃ r ∈ first :: (rest ++ [last]),
      (r.upperMillionths:ℝ) ≤ target ∧ target ≤ (r.lowerMillionths:ℝ) := by
  induction rest generalizing first with
  | nil =>
      have hPair := (List.isChain_cons_cons.mp hChain).1
      by_cases hFirst : target ≤ (first.lowerMillionths:ℝ)
      · exact ⟨first,by simp,hStart,hFirst⟩
      · have hOverlap : (last.upperMillionths:ℝ) ≤ (first.lowerMillionths:ℝ) := by
          exact_mod_cast hPair.2.2.2
        exact ⟨last,by simp,hOverlap.trans (le_of_lt (lt_of_not_ge hFirst)),hEnd⟩
  | cons next rest ih =>
      have ⟨hPair,hTail⟩ := List.isChain_cons_cons.mp hChain
      by_cases hFirst : target ≤ (first.lowerMillionths:ℝ)
      · exact ⟨first,by simp,hStart,hFirst⟩
      · have hOverlap : (next.upperMillionths:ℝ) ≤ (first.lowerMillionths:ℝ) := by
          exact_mod_cast hPair.2.2.2
        obtain ⟨r,hr,hl,hu⟩ := ih hTail (hOverlap.trans (le_of_lt (lt_of_not_ge hFirst)))
        exact ⟨r,List.mem_cons_of_mem _ hr,hl,hu⟩

/-- Every budget between the first and last rows lies between two adjacent budgets.
The chain relation can also record the comparison between the two error columns. -/
theorem band_integer_cover {R : BandTableRow → BandTableRow → Prop}
    {first last : BandTableRow} {rest : List BandTableRow}
    (hChain : (first :: (rest ++ [last])).IsChain R)
    {m : ℕ} (hStart : m ≤ first.queries) (hEnd : last.queries ≤ m) :
    ∃ r ∈ first :: (rest ++ [last]), ∃ s ∈ first :: (rest ++ [last]),
      R r s ∧ s.queries ≤ m ∧ m ≤ r.queries := by
  induction rest generalizing first with
  | nil =>
      exact ⟨first,by simp,last,by simp,(List.isChain_cons_cons.mp hChain).1,hEnd,hStart⟩
  | cons next rest ih =>
      have ⟨hPair,hTail⟩ := List.isChain_cons_cons.mp hChain
      by_cases hMid : next.queries ≤ m
      · exact ⟨first,by simp,next,by simp,hPair,hMid,hStart⟩
      · obtain ⟨r,hr,s,hs,hRS,hl,hu⟩ := ih hTail (le_of_lt (lt_of_not_ge hMid))
        exact ⟨r,List.mem_cons_of_mem _ hr,s,List.mem_cons_of_mem _ hs,hRS,hl,hu⟩

/-- Relative-budget comparison throughout the integer gap between two certified rows. -/
theorem band_adjacent_relative_budget {R₁ R₂ : ℕ → ℝ} (h₁ : Antitone R₁) (h₂ : Antitone R₂)
    {q : ℝ} (hq : 0 ≤ q) {r s : BandTableRow} (h : r.Adjacent s)
    {m : ℕ} (hm₀ : s.queries ≤ m) (hm₁ : m ≤ r.queries)
    (hupper : R₂ s.queries < (s.upperMillionths:ℝ)/1000000)
    (hlower : (r.lowerMillionths:ℝ)/1000000 < R₁ ⌈q*(r.queries:ℝ)⌉₊) :
    R₂ m < R₁ ⌈q*(m:ℝ)⌉₊ := by
  have hm₁' : (m:ℝ) ≤ (r.queries:ℝ) := by exact_mod_cast hm₁
  have hcols : (s.upperMillionths:ℝ) ≤ (r.lowerMillionths:ℝ) := by exact_mod_cast h.2.2.2
  calc
    R₂ m ≤ R₂ s.queries := h₂ hm₀
    _ < (s.upperMillionths:ℝ)/1000000 := hupper
    _ ≤ (r.lowerMillionths:ℝ)/1000000 := div_le_div_of_nonneg_right hcols (by norm_num)
    _ < R₁ ⌈q*(r.queries:ℝ)⌉₊ := hlower
    _ ≤ R₁ ⌈q*(m:ℝ)⌉₊ := h₁ (Nat.ceil_mono (mul_le_mul_of_nonneg_left hm₁' hq))

/-- Equal-budget comparison across two adjacent Panel A rows and every integer between them. -/
theorem band_adjacent_equal_budget {R₁ R₂ : ℕ → ℝ} (h₁ : Antitone R₁) (h₂ : Antitone R₂)
    {r s : BandTableRow} (h : r.EqualBudgetAdjacent s)
    {m : ℕ} (hm₀ : s.queries ≤ m) (hm₁ : m ≤ r.queries)
    (hupper : R₂ s.queries < (s.upperMillionths:ℝ)/1000000)
    (hlower : (r.equalBudgetLowerMillionths.getD 0:ℝ)/1000000 < R₁ r.queries) :
    R₂ m < (122:ℝ)/125*R₁ m := by
  have hcols :
      (125:ℝ)*(s.upperMillionths:ℝ) < 122*(r.equalBudgetLowerMillionths.getD 0:ℝ) := by exact_mod_cast h
  have hB := h₂ hm₀
  have hA := mul_le_mul_of_nonneg_left (h₁ hm₁) (by norm_num : (0:ℝ) ≤ 122/125)
  linarith only [hcols,hB,hA,hupper,hlower]

/-- For a target covered by a row, the least feasible two-batch and fixed budgets satisfy
the exact strict ratio, provided fixed feasibility and two-batch minimality hold. -/
theorem band_target_ratio {R₁ R₂ : ℕ → ℝ} (h₁ : Antitone R₁) {q target : ℝ} (hq : 0 < q)
    {r : BandTableRow} {m₁ m₂ : ℕ}
    (h₁feasible : R₁ m₁ ≤ target) (h₂least : ∀ k, R₂ k ≤ target → m₂ ≤ k)
    (ht₀ : (r.upperMillionths:ℝ)/1000000 ≤ target)
    (ht₁ : target ≤ (r.lowerMillionths:ℝ)/1000000)
    (hupper : R₂ r.queries < (r.upperMillionths:ℝ)/1000000)
    (hlower : (r.lowerMillionths:ℝ)/1000000 < R₁ ⌈q*(r.queries:ℝ)⌉₊) :
    (m₂:ℝ) < (1/q)*(m₁:ℝ) := by
  have hm₂ := h₂least r.queries ((hupper.le).trans ht₀)
  have hM : ⌈q*(r.queries:ℝ)⌉₊ < m₁ := by
    by_contra! hm₁
    exact (not_lt_of_ge (h₁feasible.trans ht₁)) (hlower.trans_le (h₁ hm₁))
  have hMc : (⌈q*(r.queries:ℝ)⌉₊:ℝ) < (m₁:ℝ) := by exact_mod_cast hM
  have hratio : q*(r.queries:ℝ) < (m₁:ℝ) := (Nat.le_ceil _).trans_lt hMc
  have h₂c : (m₂:ℝ) ≤ (r.queries:ℝ) := by exact_mod_cast hm₂
  have hfinal := (mul_le_mul_of_nonneg_left h₂c hq.le).trans_lt hratio
  rw [one_div,mul_comm,← div_eq_mul_inv]
  exact (lt_div_iff₀ hq).mpr (by simpa only [mul_comm] using hfinal)

end V8.RealModel

#print axioms V8.RealModel.band_interval_cover
#print axioms V8.RealModel.band_integer_cover
#print axioms V8.RealModel.band_adjacent_relative_budget
#print axioms V8.RealModel.band_adjacent_equal_budget
#print axioms V8.RealModel.band_target_ratio
