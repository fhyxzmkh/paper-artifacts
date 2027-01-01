import SingularFrame
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {E F H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def weakFrame (n : ℕ) (u : ℕ → E) : Prop :=
  ∀ i ∈ range n, ∀ j ∈ range n, (i ≠ j → ⟪u i,u j⟫ = 0) ∧ (u i = 0 ∨ ⟪u i,u i⟫ = 1)

theorem weak_bessel (n : ℕ) (u : ℕ → E) (h : weakFrame n u) (x : E) :
    ∑ i ∈ range n, ⟪x,u i⟫^2 ≤ ⟪x,x⟫ := by
  let y := ∑ i ∈ range n, ⟪x,u i⟫ • u i
  have e (i : ℕ) (hi : i ∈ range n) : ⟪y,u i⟫ = ⟪x,u i⟫ := by
    unfold y
    rw [sum_inner,sum_eq_single_of_mem i hi]
    · rcases (h i hi i hi).2 with z|e
      · simp [z]
      rw [real_inner_smul_left,e,mul_one]
    · intro j hj ne
      rw [real_inner_smul_left,(h j hj i hi).1 ne,mul_zero]
  have a : ⟪x,y⟫ = ∑ i ∈ range n, ⟪x,u i⟫^2 := by
    simp only [y,inner_sum,real_inner_smul_right,sq]
  have b : ⟪y,y⟫ = ∑ i ∈ range n, ⟪x,u i⟫^2 := by
    change ⟪y,∑ i ∈ range n, ⟪x,u i⟫ • u i⟫ = _
    rw [inner_sum]
    apply sum_congr rfl
    intro i hi
    rw [real_inner_smul_right,e i hi,sq]
  have c : 0 ≤ ⟪x-y,x-y⟫ := by rw [real_inner_self_eq_norm_sq]; positivity
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm x y] at c
  linarith

lemma weak_rows (n : ℕ) (u v : ℕ → E) (hu : weakFrame n u) (hv : weakFrame n v)
    (i : ℕ) : ∑ j ∈ range n, cross n u v i j ^ 2 ≤ 1 := by
  by_cases hi : i < n
  · have b := weak_bessel n v hv (u i)
    have small : ⟪u i,u i⟫ ≤ 1 := by
      rcases (hu i (mem_range.mpr hi) i (mem_range.mpr hi)).2 with z|e
      · simp [z]
      exact e.le
    have b := b.trans small
    apply le_trans _ b
    apply sum_le_sum
    intro j hj
    simp [cross,hi,mem_range.mp hj]
  · simp [cross,hi]

lemma weak_overlap (n : ℕ) (u v : ℕ → E) (hu : weakFrame n u) (hv : weakFrame n v) :
    overlap n (cross n u v) := by
  refine ⟨weak_rows n u v hu hv,?_⟩
  intro j
  apply le_trans _ (weak_rows n v u hv hu j)
  apply sum_le_sum
  intro i _
  unfold cross
  rw [real_inner_comm (u i) (v j)]
  by_cases a : i < n <;> by_cases b : j < n <;> simp [a,b]

theorem weak_trace (n : ℕ) (a b : ℕ → ℝ) (u x : ℕ → E) (v y : ℕ → F)
    (hu : weakFrame n u) (hx : weakFrame n x) (hv : weakFrame n v) (hy : weakFrame n y)
    (ad : Antitone a) (bd : Antitone b) (an : a n=0) (bn : b n=0)
    (outer : E → F → H)
    (factor : ∀ l r l' r', ⟪outer l r,outer l' r'⟫ = ⟪l,l'⟫*⟪r,r'⟫) :
    ⟪series n a u v outer,series n b x y outer⟫ ≤ ∑ i ∈ range n, a i*b i := by
  refine le_trans ?_ (trace_support n a b _ _ ad bd an bn
    (weak_overlap n u x hu hx) (weak_overlap n v y hv hy))
  unfold series
  rw [sum_inner]
  apply sum_le_sum
  intro i hi
  rw [real_inner_smul_left,inner_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  simp [real_inner_smul_right,factor,cross,mem_range.mp hi,mem_range.mp hj]
end NNM


