import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Paper

open scoped BigOperators NNReal

noncomputable def rowContinuousLinearMap {κ : Type*} [Fintype κ] (row : κ → ℝ) :
    (κ → ℝ) →L[ℝ] ℝ :=
  ∑ j, row j • ContinuousLinearMap.proj j

theorem rowContinuousLinearMap_apply {κ : Type*} [Fintype κ] (row x : κ → ℝ) :
    rowContinuousLinearMap row x = ∑ j, row j*x j := by
  simp only [rowContinuousLinearMap,sum_apply,smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul]

noncomputable def matrixContinuousLinearMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℝ) : (κ → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i => rowContinuousLinearMap (A i)

theorem matrixContinuousLinearMap_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℝ) (x : κ → ℝ) (i : ι) :
    matrixContinuousLinearMap A x i = ∑ j, A i j*x j :=
  rowContinuousLinearMap_apply (A i) x

theorem matrixContinuousLinearMap_nnNorm_le {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    (A : ι → κ → ℝ) {q : ℝ≥0} (h : ∀ i, ∑ j, |A i j| ≤ (q : ℝ)) :
    ‖matrixContinuousLinearMap A‖₊ ≤ q := by
  change ‖matrixContinuousLinearMap A‖ ≤ (q : ℝ)
  apply ContinuousLinearMap.opNorm_le_bound _ q.2
  intro x
  rw [pi_norm_le_iff_of_nonempty]
  intro i
  rw [matrixContinuousLinearMap_apply,Real.norm_eq_abs]
  calc
    _ ≤ ∑ j, |A i j*x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)
    _ = (∑ j, |A i j|)*‖x‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

theorem id_sub_matrixContinuousLinearMap_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A J : ι → ι → ℝ) :
    ContinuousLinearMap.id ℝ (ι → ℝ)-(matrixContinuousLinearMap A).comp (matrixContinuousLinearMap J) =
      matrixContinuousLinearMap (fun i j => (if i=j then 1 else 0)-∑ k, A i k*J k j) := by
  ext x i
  change x i-matrixContinuousLinearMap A (matrixContinuousLinearMap J x) i = _
  simp only [matrixContinuousLinearMap_apply,sub_mul,Finset.sum_sub_distrib]
  have hd : (∑ j : ι, (if i=j then (1 : ℝ) else 0)*x j) = x i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  have hc : (∑ k, A i k*(∑ j, J k j*x j)) =
      ∑ j, (∑ k, A i k*J k j)*x j := by
    simp_rw [Finset.mul_sum,Finset.sum_mul,mul_assoc]
    exact Finset.sum_comm
  rw [hd,hc]

end Paper

