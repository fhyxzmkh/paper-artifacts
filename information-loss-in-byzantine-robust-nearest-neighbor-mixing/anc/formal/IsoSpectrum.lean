import IsoExact
open Matrix Finset
noncomputable section
namespace NNM

variable {I : Type} [Fintype I] [DecidableEq I]

def gramDiag (X : Sq I) : Prop :=
  ∀ i j, i ≠ j → (Xᵀ * X) i j = 0

def specSum (X : Sq I) (f : ℝ → ℝ) := ∑ i, f ((Xᵀ * X) i i)

lemma extend_diag (P : ℕ) (X : Sq I) (x : ℝ) (d : gramDiag X) :
    gramDiag (extendSq P X x) := by
  intro i j h
  rw [extend_cross]
  cases i <;> cases j <;> simp [extendSq,blockPair,Matrix.one_apply] at h ⊢
  · exact d _ _ h
  · simp [h]

lemma extend_spec (P : ℕ) (X : Sq I) (x : ℝ) (f : ℝ → ℝ) :
    specSum (extendSq P X x) f = specSum X f + P*f (x*x) := by
  rw [specSum,extend_cross]
  simp [extendSq,blockPair,Fintype.sum_sum_type,specSum]

lemma tiny_spec (x y : ℝ) (f : ℝ → ℝ) :
    gramDiag (tiny x y) ∧ specSum (tiny x y) f = f (x*x) + f (y*y) := by
  constructor
  · apply extend_diag
    exact fun i j ne => False.elim (ne (Subsingleton.elim _ _))
  rw [tiny,extend_spec]
  simp [specSum,Matrix.mul_apply]

variable {ι : Type} [DecidableEq ι]
theorem iso_spectrum (P : ℕ) (D U : Finset ι) (a b s : ℝ) (hs : s^2=1)
    (i : ι) (f : ℝ → ℝ) :
    let X := doubleX P U (tips D U) a b s i
    gramDiag X ∧ specSum X f = f 0 + f (1/4) +
      P*f (((b-a)/Real.sqrt P)^2) + P*f ((a/Real.sqrt P)^2) := by
  dsimp only [doubleX,twin]
  constructor
  · apply extend_diag
    apply extend_diag
    unfold tips
    split_ifs <;> exact (tiny_spec _ _ f).1
  rw [extend_spec,extend_spec,←pow_two,←pow_two]
  have e : specSum (tips D U i) f = f 0 + f (1/4) := by
    unfold tips
    split_ifs <;> rw [(tiny_spec _ _ f).2] <;> norm_num <;> ring
  rw [e]
  by_cases h : i ∈ U
  · simp only [sig,h,ite_true,div_pow,mul_pow,hs,one_mul,show (a-b)^2=(b-a)^2 by ring]
    ring
  simp only [sig,h,ite_false,sub_zero,div_pow,mul_pow,hs,one_mul]
end NNM
