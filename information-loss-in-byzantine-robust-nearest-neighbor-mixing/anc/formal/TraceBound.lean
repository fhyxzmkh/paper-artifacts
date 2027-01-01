import Basic
open Finset
noncomputable section
namespace NNM

-- Indicator of an initial segment.
def cut (k i : ℕ) : ℝ := if i ≤ k then 1 else 0

lemma peel (a : ℕ → ℝ) (n i : ℕ) :
    (∑ k ∈ range n, (a k-a (k+1))*cut k i) =
      if i < n then a i-a n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    rcases lt_trichotomy i n with h|h|h
    · rw [ite_eq_left h,ite_eq_left (by omega : i < n+1),cut,ite_eq_left h.le]; ring
    · subst n; simp [cut]
    · simp [cut,not_le.mpr h,not_lt.mpr h.le,not_lt.mpr (show n+1 ≤ i by omega)]

lemma weighted_prefix (n : ℕ) (a x y : ℕ → ℝ) (dec : Antitone a)
    (last : a n = 0)
    (bd : ∀ k ∈ range n, ∑ i ∈ range n, cut k i*x i ≤ ∑ i ∈ range n, cut k i*y i) :
    ∑ i ∈ range n, a i*x i ≤ ∑ i ∈ range n, a i*y i := by
  have rep (z : ℕ → ℝ) : ∑ i ∈ range n, a i*z i =
      ∑ k ∈ range n, (a k-a (k+1)) * ∑ i ∈ range n, cut k i*z i := by
    simp only [mul_sum,←mul_assoc]
    rw [sum_comm (s:=range n) (t:=range n)]
    apply sum_congr rfl
    intro i hi
    rw [←sum_mul,peel,ite_eq_left (mem_range.mp hi),last,sub_zero]
  rw [rep x,rep y]
  exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (bd k hk)
    (sub_nonneg.mpr (dec (Nat.le_succ _)))

-- Doubly substochastic rearrangement; no SVD facts used here.
theorem rearrange (n : ℕ) (a b : ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    (ad : Antitone a) (bd : Antitone b) (an : a n=0) (bn : b n=0)
    (nn : ∀ i j, 0 ≤ w i j)
    (rows : ∀ i, ∑ j ∈ range n, w i j ≤ 1)
    (cols : ∀ j, ∑ i ∈ range n, w i j ≤ 1) :
    ∑ i ∈ range n, a i*(∑ j ∈ range n, b j*w i j) ≤
      ∑ i ∈ range n, a i*b i := by
  apply weighted_prefix n a _ _ ad an
  intro k hk
  simp only [mul_sum]
  rw [sum_comm]
  have e (j : ℕ) : ∑ i ∈ range n, cut k i*(b j*w i j) =
      b j*∑ i ∈ range n, cut k i*w i j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  simp only [e]
  conv_rhs => arg 2; ext i; rw [mul_comm]
  apply weighted_prefix n b _ _ bd bn
  intro l hl
  have test (x y : ℕ) : cut x y ≤ 1 ∧ 0 ≤ cut x y := by unfold cut; split <;> norm_num
  rcases le_total l k with h|h
  · apply sum_le_sum
    intro j _
    by_cases hj : j ≤ l
    · rw [cut,ite_eq_left hj,one_mul,one_mul,cut,ite_eq_left (hj.trans h)]
      exact le_trans (sum_le_sum (fun i _ => mul_le_of_le_one_left (nn i j) (test k i).1)) (cols j)
    · simp [cut,hj]
  · simp only [mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    by_cases hi : i ≤ k
    · simp only [show cut k i = 1 from ite_eq_left hi,mul_one,one_mul]
      rw [cut,ite_eq_left (hi.trans h)]
      exact le_trans (sum_le_sum (fun j _ => mul_le_of_le_one_left (nn i j) (test l j).1)) (rows i)
    · simp [cut,hi]

-- Singular-frame coordinates. The two overlap matrices of left and right
-- singular vectors have row and column squared sums at most one.
def overlap (n : ℕ) (u : ℕ → ℕ → ℝ) : Prop :=
  (∀ i, ∑ j ∈ range n, (u i j)^2 ≤ 1) ∧ (∀ j, ∑ i ∈ range n, (u i j)^2 ≤ 1)

theorem trace_support (n : ℕ) (a b : ℕ → ℝ) (u v : ℕ → ℕ → ℝ)
    (ad : Antitone a) (bd : Antitone b) (an : a n=0) (bn : b n=0)
    (hu : overlap n u) (hv : overlap n v) :
    ∑ i ∈ range n, a i*(∑ j ∈ range n, b j*(u i j*v i j)) ≤
      ∑ i ∈ range n, a i*b i := by
  let w := fun i j => ((u i j)^2+(v i j)^2)*(2:ℝ)⁻¹
  have rows (i : ℕ) : ∑ j ∈ range n, w i j ≤ 1 := by
    unfold w
    rw [←sum_mul,sum_add_distrib]
    linarith [hu.1 i,hv.1 i]
  have cols (j : ℕ) : ∑ i ∈ range n, w i j ≤ 1 := by
    unfold w
    rw [←sum_mul,sum_add_distrib]
    linarith [hu.2 j,hv.2 j]
  refine le_trans ?_ (rearrange n a b w ad bd an bn (fun i j => by unfold w; positivity) rows cols)
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (an ▸ ad (mem_range.mp hi).le : 0 ≤ a i)
  apply sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (bn ▸ bd (mem_range.mp hj).le : 0 ≤ b j)
  unfold w
  nlinarith [sq_nonneg (u i j-v i j)]

end NNM
