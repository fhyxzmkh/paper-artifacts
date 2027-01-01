import TraceBound
import Mathlib.Analysis.InnerProductSpace.Basic
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {E F H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def frame (n : ℕ) (u : ℕ → E) : Prop :=
  ∀ i ∈ range n, ∀ j ∈ range n, ⟪u i,u j⟫ = if i=j then 1 else 0

theorem finite_bessel (n : ℕ) (u : ℕ → E) (h : frame n u) (x : E) :
    ∑ i ∈ range n, ⟪x,u i⟫^2 ≤ ⟪x,x⟫ := by
  let y := ∑ i ∈ range n, ⟪x,u i⟫ • u i
  have e (i : ℕ) (hi : i ∈ range n) : ⟪y,u i⟫ = ⟪x,u i⟫ := by
    unfold y
    rw [sum_inner,sum_eq_single_of_mem i hi]
    · rw [real_inner_smul_left,h i hi i hi,ite_eq_left rfl,mul_one]
    · intro j hj ne
      rw [real_inner_smul_left,h j hj i hi,ite_eq_right ne,mul_zero]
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

def cross (n : ℕ) (u v : ℕ → E) (i j : ℕ) :=
  if i<n ∧ j<n then ⟪u i,v j⟫ else (0:ℝ)

lemma cross_rows (n : ℕ) (u v : ℕ → E) (hu : frame n u) (hv : frame n v)
    (i : ℕ) : ∑ j ∈ range n, cross n u v i j ^ 2 ≤ 1 := by
  by_cases hi : i < n
  · have b := finite_bessel n v hv (u i)
    rw [hu i (mem_range.mpr hi) i (mem_range.mpr hi),ite_eq_left rfl] at b
    apply le_trans _ b
    apply sum_le_sum
    intro j hj
    simp [cross,hi,mem_range.mp hj]
  · simp [cross,hi]

lemma cross_overlap (n : ℕ) (u v : ℕ → E) (hu : frame n u) (hv : frame n v) :
    overlap n (cross n u v) := by
  refine ⟨cross_rows n u v hu hv,?_⟩
  intro j
  apply le_trans _ (cross_rows n v u hv hu j)
  apply sum_le_sum
  intro i _
  unfold cross
  rw [real_inner_comm (u i) (v j)]
  by_cases a : i < n <;> by_cases b : j < n <;> simp [a,b]

def series (n : ℕ) (a : ℕ → ℝ) (u : ℕ → E) (v : ℕ → F) (outer : E → F → H) :=
  ∑ i ∈ range n, a i • outer (u i) (v i)

-- Von Neumann inequality for any supplied pair of real singular frames.
theorem frame_trace (n : ℕ) (a b : ℕ → ℝ) (u x : ℕ → E) (v y : ℕ → F)
    (hu : frame n u) (hx : frame n x) (hv : frame n v) (hy : frame n y)
    (ad : Antitone a) (bd : Antitone b) (an : a n=0) (bn : b n=0)
    (outer : E → F → H)
    (factor : ∀ l r l' r', ⟪outer l r,outer l' r'⟫ = ⟪l,l'⟫*⟪r,r'⟫) :
    ⟪series n a u v outer,series n b x y outer⟫ ≤ ∑ i ∈ range n, a i*b i := by
  refine le_trans ?_ (trace_support n a b _ _ ad bd an bn
    (cross_overlap n u x hu hx) (cross_overlap n v y hv hy))
  unfold series
  rw [sum_inner]
  apply sum_le_sum
  intro i hi
  rw [real_inner_smul_left,inner_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  simp [real_inner_smul_right,factor,cross,mem_range.mp hi,mem_range.mp hj]
end NNM
