import SpectralCertificate
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n p : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E]

def gramRootRows (X : Rows n E) : Coeff n :=
  fun i j => lengths X i * leftBasis X i j

theorem gram_root (X : Rows n E) (i j : Fin n) :
    ∑ k, gramRootRows X k i * gramRootRows X k j = ⟪X i,X j⟫ := by
  let b := leftBasis X
  let Y := turn b X
  have o : orthRows Y := rotate_orth X
  have inv : turn (flipCoeff b) Y = X := turn_inv _ (diagonalize X).choose_spec.2.1 X
  have e (l : Fin n) : X l = ∑ k, b k l • Y k :=
    congrArg (fun T : Rows n E => T l) inv.symm
  rw [e i,e j,sum_inner]
  apply sum_congr rfl
  intro k _
  rw [inner_sum,sum_eq_single_of_mem k (mem_univ _)]
  · rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
    change (‖Y k‖*b k i)*(‖Y k‖*b k j) = _
    ring
  intro l _ ne
  rw [real_inner_smul_left,real_inner_smul_right,o k l ne.symm,mul_zero,mul_zero]

theorem cost_as_product (V J : Fin n → Rows p E) (S : Submodule ℝ (Rows p E)) :
    residualCost V J S =
      reward (turn (gramRootRows (stack V)) (stack (fun i => J i - S.starProjection (J i)))) := by
  unfold residualCost
  congr 1
  ext i : 1
  let Y := stack (fun i => J i - S.starProjection (J i))
  change lengths (stack V) i • (∑ j, leftBasis (stack V) i j • Y j) =
    ∑ j, (lengths (stack V) i * leftBasis (stack V) i j) • Y j
  simp only [Finset.smul_sum,smul_smul]
end NNM
