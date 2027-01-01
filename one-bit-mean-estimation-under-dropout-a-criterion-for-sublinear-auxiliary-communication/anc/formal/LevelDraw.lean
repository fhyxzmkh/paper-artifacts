import OrdinaryPay
open MeasureTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 1800000

/-- Tail at an integer level. Comparisons in cell i (zero based) return
    one exactly at levels larger than i. -/
def levelTail (k : ℕ) (p t : ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => if h : i < k then p-t*cellDirection ⟨i,h⟩ else 0

def levelMass (k : ℕ) (p t : ℝ) (r : ℕ) :=
  levelTail k p t r - levelTail k p t (r+1)

theorem level_prefix (k n : ℕ) (p t : ℝ) :
    (∑ r ∈ range n, levelMass k p t r) = 1 - levelTail k p t n := by
  unfold levelMass
  rw [sum_range_sub',levelTail]

theorem level_total (k : ℕ) (p t : ℝ) :
    (∑ r ∈ range (k+1), levelMass k p t r) = 1 := by
  simp [level_prefix,levelTail]

theorem tilt_range {k : ℕ} {p t : ℝ} (ht : 0 ≤ t) (hp : t ≤ p) (hq : t ≤ 1-p)
    (i : Fin k) : p-t*cellDirection i ∈ Set.Icc (0:ℝ) 1 := by
  have h := abs_le.mp (direction_range i)
  constructor <;> nlinarith [h.1,h.2]

theorem level_nonneg {k : ℕ} {p t : ℝ} (ht : 0 ≤ t) (hp : t ≤ p) (hq : t ≤ 1-p)
    (r : ℕ) : 0 ≤ levelMass k p t r := by
  unfold levelMass
  rw [sub_nonneg]
  cases r with
  | zero =>
    rw [levelTail,levelTail]
    split
    next h => exact (tilt_range ht hp hq ⟨0,h⟩).2
    next => norm_num
  | succ i =>
    rw [levelTail,levelTail]
    split
    next hi =>
      rw [dite_eq_left (show i < k by omega)]
      have h : cellDirection (k:=k) ⟨i,by omega⟩ ≤ cellDirection (k:=k) ⟨i+1,hi⟩ := by
        unfold cellDirection
        apply div_le_div_of_nonneg_right _ (by positivity)
        push_cast
        linarith
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left h ht) _
    next =>
      split
      next h => exact (tilt_range ht hp hq ⟨i,h⟩).1
      next => exact le_rfl

theorem level_bit {k : ℕ} (p t : ℝ) (i : Fin k) (a b : ℝ) :
    (∑ r ∈ range (k+1), levelMass k p t r * (if i.val < r then a else b)) =
      (p-t*cellDirection i)*a+(1-(p-t*cellDirection i))*b := by
  have hs : (∑ r ∈ Ico (i.val+1) (k+1), levelMass k p t r) = p-t*cellDirection i := by
    have he := sum_range_add_sum_Ico (fun r => levelMass k p t r)
      (show i.val+1 ≤ k+1 by omega)
    rw [level_total,level_prefix,levelTail,dite_eq_left i.isLt] at he
    linarith
  rw [← sum_range_add_sum_Ico _ (show i.val+1 ≤ k+1 by omega)]
  have h1 : (∑ r ∈ range (i.val+1), levelMass k p t r * (if i.val < r then a else b)) =
      ∑ r ∈ range (i.val+1), levelMass k p t r*b := by
    apply sum_congr rfl
    intro r hr
    rw [ite_eq_right (not_lt.mpr (Nat.le_of_lt_succ (mem_range.mp hr)))]
  have h2 : (∑ r ∈ Ico (i.val+1) (k+1), levelMass k p t r * (if i.val < r then a else b)) =
      ∑ r ∈ Ico (i.val+1) (k+1), levelMass k p t r*a := by
    apply sum_congr rfl
    intro r hr
    rw [ite_eq_left (show i.val < r from (mem_Ico.mp hr).1)]
  rw [h1,h2,← sum_mul,← sum_mul,level_prefix,levelTail,dite_eq_left i.isLt,hs,add_comm]

/-- Product expectation expanded one participant at a time. -/
def levelDraw {k : ℕ} (w : ℕ → ℝ) : List (Fin k) → (ℕ → ℝ) → ℝ
  | [], h => h 0
  | i::is, h => ∑ r ∈ range (k+1), w r *
      levelDraw w is (fun n => h (if i.val < r then n+1 else n))

theorem independent_levels {k : ℕ} (p t : ℝ) (is : List (Fin k)) (h : ℕ → ℝ) :
    levelDraw (levelMass k p t) is h = tilted p t (is.map cellDirection) h := by
  induction is generalizing h with
  | nil => rfl
  | cons i is ih =>
    rw [levelDraw,List.map_cons,tilted,← level_bit]
    apply sum_congr rfl
    intro r _
    rw [ih]
    by_cases hr : i.val < r <;> simp [hr]

theorem zero_tilt_levels {k : ℕ} (p : ℝ) (is : List (Fin k)) (h : ℕ → ℝ) :
    levelDraw (levelMass k p 0) is h = bern p is.length h := by
  rw [independent_levels,at_zero,List.length_map]


theorem level_mean {k : ℕ} (p t : ℝ) :
    (∑ r ∈ range (k+1), (r:ℝ)*levelMass k p t r) = k*p := by
  have h (n : ℕ) : (∑ r ∈ range (n+1), (r:ℝ)*levelMass k p t r) =
      (∑ i ∈ range n, levelTail k p t (i+1)) - n*levelTail k p t (n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,sum_range_succ,levelMass,Nat.cast_add_one]
      ring
  have hdir (n : ℕ) : (∑ i ∈ range n, (2*(i:ℝ)+1-k)) = (n:ℝ)*(n-k) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,Nat.cast_add_one]; ring
  have he : (∑ i ∈ range k, levelTail k p t (i+1)) =
      ∑ i ∈ range k, (p-t*((2*(i:ℝ)+1-k)/(2*k))) := by
    apply sum_congr rfl
    intro i hi
    rw [levelTail,dite_eq_left (mem_range.mp hi)]
    rfl
  rw [h,he,sum_sub_distrib,← mul_sum,← Finset.sum_div,hdir]
  simp [levelTail]

theorem cell_comparison {k : ℕ} (i : Fin k) (u x : ℝ) (r : ℕ)
    (hl : u+i.val < x) (hu : x < u+i.val+1) :
    x < u+r ↔ i.val < r := by
  constructor
  · intro h
    exact_mod_cast (by linarith : (i.val:ℝ) < r)
  · intro h
    have h' : (i.val:ℝ)+1 ≤ r := by exact_mod_cast h
    linarith

end Dropout

#print axioms Dropout.level_prefix
#print axioms Dropout.level_total
#print axioms Dropout.tilt_range
#print axioms Dropout.level_nonneg
#print axioms Dropout.level_bit
#print axioms Dropout.independent_levels
#print axioms Dropout.zero_tilt_levels
#print axioms Dropout.level_mean
#print axioms Dropout.cell_comparison
