import RotateRows
import Mathlib.Analysis.InnerProductSpace.Spectrum
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def synth (X : Rows n E) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E where
  toFun a := ∑ i, a i • X i
  map_add' a b := by simp [add_smul,sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum,smul_smul]

theorem diagonalize (X : Rows n E) :
    ∃ b : Coeff n, orthoCoeff b ∧ orthoCoeff (flipCoeff b) ∧ orthRows (turn b X) := by
  let T := synth X
  have sym := LinearMap.isSymmetric_adjoint_comp_self T
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  let B := sym.eigenvectorBasis hn
  let b : Coeff n := fun i j => B i j
  refine ⟨b,?_,?_,?_⟩
  · intro i j
    have e := orthonormal_iff_ite.mp B.orthonormal i j
    simpa [PiLp.inner_apply, RCLike.inner_apply, b, mul_comm] using e
  · intro i j
    have e := B.sum_inner_mul_inner (EuclideanSpace.single i (1:ℝ))
      (EuclideanSpace.single j (1:ℝ))
    simpa [EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,
      flipCoeff,b,PiLp.single_apply,eq_comm] using e
  · intro i j ne
    change ⟪T (B i),T (B j)⟫ = 0
    rw [← LinearMap.adjoint_inner_right]
    have ev : LinearMap.adjoint T (T (B j)) = sym.eigenvalues hn j • B j :=
      sym.apply_eigenvectorBasis hn j
    rw [ev,real_inner_smul_right,B.orthonormal.2 ne,mul_zero]
end NNM
