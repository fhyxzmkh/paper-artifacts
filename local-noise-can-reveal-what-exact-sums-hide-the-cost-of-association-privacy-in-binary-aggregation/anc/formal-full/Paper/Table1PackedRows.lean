import Paper.LatticePackedArithmetic
import Paper.Table1PackedInput
import Mathlib.Data.Nat.Choose.Sum

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {N : ℕ} [NeZero N]

def cyclicPushforward {α R : Type*} [Fintype α] [AddCommMonoid R]
    (encode : α → ZMod N) (weight : α → R) (i : ZMod N) : R :=
  ∑ j, if encode j = i then weight j else 0

theorem packCyclicDigits_pushforward {α : Type*} [Fintype α] (B : ℕ)
    (encode : α → ZMod N) (weight : α → ℕ) :
    packCyclicDigits B (cyclicPushforward encode weight) =
      ∑ i, weight i * B^(encode i).val := by
  simp only [packCyclicDigits, cyclicPushforward, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

omit [NeZero N] in
theorem cyclicPushforward_cast_le {α : Type*} [Fintype α] {Q : ℕ}
    (encode : α → ZMod N) {a : α → ℕ} {b : α → ℝ}
    (h : ∀ i, (a i : ℝ)/Q ≤ b i) (j : ZMod N) :
    (↑(cyclicPushforward encode a j) : ℝ)/Q ≤ cyclicPushforward encode b j := by
  simp only [cyclicPushforward, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hi
  · exact h i
  · simp

private theorem list_foldl_add_map_sum {α : Type*} (s : List α) (f : α → ℕ) (k : ℕ) :
    s.foldl (fun acc x => acc+f x) k = k+(s.map f).sum := by
  induction s generalizing k with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem list_sum_fin_range (len : ℕ) (f : ℕ → ℕ) :
    ((List.range len).map f).sum = ∑ i : Fin len, f i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  simpa only [List.toFinset_range] using
    (List.sum_toFinset f (List.nodup_range (n := len))).symm

def packedBlockIndex (P Q : ℕ) (negate : Bool) (x y : ℕ) : ℕ :=
  let i := (Q*x+P*y)%(P*Q)
  if negate then (P*Q-i)%(P*Q) else i

theorem packedBlockRow_eq_sum (P Q w a b : ℕ) (c : ℕ → ℕ → ℕ) (negate : Bool) :
    packedBlockRow P Q w a b c negate =
      ∑ x : Fin (a+1), ∑ y : Fin (b+1), c x.val y.val * ((2 : ℕ)^w)^
        (packedBlockIndex P Q negate x.val y.val) := by
  cases negate <;> simp [packedBlockRow, packedBlockIndex, Nat.shiftLeft_eq, pow_mul,
    list_foldl_add_map_sum, list_sum_fin_range]


theorem Table1ThresholdWeights.highCount_eq_sum (d : Table1ThresholdWeights) :
    d.highCount =
      ∑ i : Fin (d.dimension+1), if d.cutoffCount ≤ i.val then d.dimension.choose i.val else 0 := by
  unfold Table1ThresholdWeights.highCount
  simp only [← Nat.choose_eq_fast_choose]
  have hStep : (fun acc i => if d.cutoffCount ≤ i then acc+d.dimension.choose i else acc) =
      (fun acc i => acc+(if d.cutoffCount ≤ i then d.dimension.choose i else 0)) := by
    funext acc i
    split_ifs <;> simp
  rw [hStep, list_foldl_add_map_sum, Nat.zero_add, list_sum_fin_range]

theorem Table1ThresholdWeights.highCount_le (d : Table1ThresholdWeights) :
    d.highCount ≤ 2^d.dimension := by
  rw [d.highCount_eq_sum]
  refine (Finset.sum_le_sum (g := fun i : Fin (d.dimension+1) => d.dimension.choose i.val)
    (fun i _ => ?_)).trans_eq ?_
  · split <;> omega
  · rw [Fin.sum_univ_eq_sum_range, Nat.sum_range_choose]

end Paper

