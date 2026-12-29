import Dilation
import EigKernel
import ActualGram
open Unitary
open Matrix MeasureTheory ProbabilityTheory Finset Real
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ

open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "γ" => stdGaussian E

local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)
open InnerProductSpace

def eigAbs {S : Mat} (h : S.IsHermitian) (k : ℕ) := ∑ i, |h.eigenvalues i| ^ k

lemma third_majorant {A B : Mat} (a : A.PosSemidef) (b : B.PosSemidef) :
    eigAbs (a.isHermitian.sub b.isHermitian) 3 ≤ ((A-B)^2*(A+B)).trace := by
  let h := a.isHermitian.sub b.isHermitian
  let U := h.eigenvectorUnitary
  let φ := conjStarAlgAut ℝ _ U
  have e : φ.symm (A-B) = diagonal h.eigenvalues := by
    apply φ.injective
    change φ (φ.symm (A-B)) = φ _
    rw [StarAlgEquiv.apply_symm_apply]
    simpa only [RCLike.ofReal_real_eq_id,Function.comp_def,id_eq] using h.spectral_theorem
  have tr (X : Mat) : (φ.symm X).trace = X.trace := by
    rw [← unitary_trace U (φ.symm X)]
    exact congrArg Matrix.trace (φ.apply_symm_apply X)
  have p : (φ.symm A).PosSemidef := by
    unfold φ; rw [conjStarAlgAut_symm_apply]; exact a.conjTranspose_mul_mul_same _
  have q : (φ.symm B).PosSemidef := by
    unfold φ; rw [conjStarAlgAut_symm_apply]; exact b.conjTranspose_mul_mul_same _
  rw [← tr, map_mul,map_pow,e,diagonal_pow,map_add]
  unfold eigAbs
  apply sum_le_sum
  intro i _
  have hi := congrArg (fun X : Mat => X i i) e
  simp only [map_sub,Matrix.sub_apply,diagonal_apply_eq] at hi
  have hl : |h.eigenvalues i| ≤ (φ.symm A) i i + (φ.symm B) i i := by
    rw [← hi,abs_le]
    constructor <;> linarith [p.diag_nonneg (i:=i),q.diag_nonneg (i:=i)]
  simp only [diag_apply,diagonal_mul,Pi.pow_apply,Matrix.add_apply]
  change |h.eigenvalues i|^3 ≤ _
  rw [pow_succ,sq_abs]
  exact mul_le_mul_of_nonneg_left hl (sq_nonneg _)

lemma cubic_difference (A B : Mat) :
    ((A-B)^2*(A+B)).trace = (A^3).trace + (B^3).trace -
      (A^2*B).trace - (B^2*A).trace := by
  have h (X Y : Mat) : (X*Y*X).trace = (X*X*Y).trace := trace_mul_cycle _ _ _
  have g (X Y : Mat) : (Y*X*X).trace = (X*X*Y).trace :=
    (trace_mul_cycle _ _ _).trans (h X Y)
  simp only [pow_succ,pow_zero,Matrix.one_mul,sub_mul,mul_sub,mul_add,trace_sub,trace_add]
  rw [h A B,h B A,g A B,g B A]
  ring

theorem center_third {A B : Mat} (a : A.PosSemidef) (b : B.PosSemidef) :
    eigAbs (a.isHermitian.sub b.isHermitian) 3 ≤
      (A^3).trace + (B^3).trace - (B^2*A).trace := by
  have h := third_majorant a b
  rw [cubic_difference] at h
  have g := (b.conjTranspose_mul_mul_same A).trace_nonneg
  rw [a.isHermitian.eq,trace_mul_cycle,← sq] at g
  linarith

theorem trace_young {S : Mat} (h : S.IsHermitian) (t : ℝ) :
    2*t*(S^2).trace ≤ t^2 * eigAbs h 1 + eigAbs h 3 := by
  have eq : (S^2).trace = ∑ i, (h.eigenvalues i)^2 := by
    have e := h.spectral_theorem
    conv_lhs => rw [e,← map_pow,unitary_trace,diagonal_pow,trace_diagonal]
    simp
  rw [eq]
  simp only [eigAbs,Finset.mul_sum,← sum_add_distrib,pow_one]
  apply sum_le_sum
  intro i _
  have h0 := mul_nonneg (abs_nonneg (h.eigenvalues i)) (sq_nonneg (t-|h.eigenvalues i|))
  rw [← sq_abs (h.eigenvalues i)]
  linarith only [h0]

end
end Polar

#print axioms Polar.third_majorant
#print axioms Polar.cubic_difference
#print axioms Polar.center_third
#print axioms Polar.trace_young
