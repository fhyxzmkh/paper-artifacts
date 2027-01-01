import CertificateRows
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem ordered_turn (X : Rows n E) :
    ∃ b : Coeff n, orthoCoeff b ∧ orthoCoeff (flipCoeff b) ∧ orthRows (turn b X) ∧
      Antitone (fun i => ‖(turn b X) i‖) := by
  let T := synth X
  have sym := LinearMap.isSymmetric_adjoint_comp_self T
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  let B := sym.eigenvectorBasis hn
  let b : Coeff n := fun i j => B i j
  refine ⟨b,?_,?_,?_,?_⟩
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
  · have sq (i : Fin n) : ‖(turn b X) i‖^2 = sym.eigenvalues hn i := by
      change ‖T (B i)‖^2 = _
      rw [←real_inner_self_eq_norm_sq,←LinearMap.adjoint_inner_right,
        show LinearMap.adjoint T (T (B i)) = sym.eigenvalues hn i • B i from sym.apply_eigenvectorBasis hn i,real_inner_smul_right,
        real_inner_self_eq_norm_sq,B.orthonormal.1 i,one_pow,mul_one]
    intro i j le
    have h := sym.eigenvalues_antitone hn le
    rw [←sq i,←sq j] at h
    dsimp only
    nlinarith [norm_nonneg ((turn b X) i),norm_nonneg ((turn b X) j)]

def padSeq {A : Type} [Zero A] (v : Fin n → A) (i : ℕ) : A :=
  if h : i < n then v ⟨i,h⟩ else 0

lemma pad_get {A : Type} [Zero A] (v : Fin n → A) (i : Fin n) :
    padSeq v i = v i := by simp [padSeq]

lemma pad_desc (v : Fin n → ℝ) (ad : Antitone v) (nn : ∀ i, 0 ≤ v i) :
    Antitone (padSeq v) := by
  intro i j le
  unfold padSeq
  split <;> split
  · exact ad le
  · omega
  · exact nn _
  · exact le_rfl
end NNM


