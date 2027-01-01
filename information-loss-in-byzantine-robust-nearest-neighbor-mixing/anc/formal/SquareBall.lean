import GraphReport
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
open Matrix Finset
noncomputable section
namespace NNM

variable {I J : Type} [Fintype I] [Fintype J]

def ballSq (I : Type) [Fintype I] : Set (Sq I) :=
  {A | ∀ v : I → ℝ, ∑ i, ((A *ᵥ v) i)^2 ≤ ∑ i, v i ^ 2}

def gain (D A : Sq I) := ∑ i, ∑ j, D i j * A i j

lemma entry_sq (A : Sq I) (h : A ∈ ballSq I) (i j : I) : (A i j)^2 ≤ 1 := by
  classical
  have e := h (fun l => if l=j then 1 else 0)
  simp [mulVec,dotProduct,ite_pow] at e
  exact (single_le_sum (f := fun l => (A l j)^2) (fun l _ => sq_nonneg _) (mem_univ i)).trans e

lemma compact_sq : IsCompact (ballSq I) := by
  have cl : IsClosed (ballSq I) := by
    unfold ballSq
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro v
    apply isClosed_le _ continuous_const
    simp only [mulVec,dotProduct]
    fun_prop
  have k := isCompact_univ_pi (fun _ : I => isCompact_univ_pi (fun _ : I =>
    isCompact_Icc (a := (-1:ℝ)) (b := 1)))
  apply k.of_isClosed_subset cl
  intro A h i _ j _
  constructor <;> nlinarith [entry_sq A h i j]

theorem square_winner (D : Sq I) :
    ∃ A ∈ ballSq I, ∀ B ∈ ballSq I, gain D B ≤ gain D A := by
  have z : (0 : Sq I) ∈ ballSq I := by
    intro v
    simp
    positivity
  have c : Continuous (gain D) := by unfold gain; fun_prop
  exact compact_sq.exists_isMaxOn ⟨0,z⟩ c.continuousOn

lemma joint_ball (A : Sq I) (B : Sq J) (a : A ∈ ballSq I) (b : B ∈ ballSq J) :
    blockPair A B ∈ ballSq (I ⊕ J) := by
  intro v
  simp only [blockPair,fromBlocks_mulVec,zero_mulVec,zero_add,add_zero,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  exact add_le_add (a (v ∘ Sum.inl)) (b (v ∘ Sum.inr))

lemma head_ball (A : Sq (I ⊕ J)) (a : A ∈ ballSq (I ⊕ J)) :
    A.toBlocks₁₁ ∈ ballSq I := by
  intro v
  have e := a (Sum.elim v 0)
  simp [Fintype.sum_sum_type,mulVec,dotProduct] at e
  exact (le_add_of_nonneg_right (by positivity)).trans e

lemma gain_tail [DecidableEq J] (D : Sq I) (c : ℝ) (A : Sq (I ⊕ J)) :
    gain (blockPair D (c • (1 : Sq J))) A =
      gain D A.toBlocks₁₁ + c * ∑ j : J, A (.inr j) (.inr j) := by
  simp [gain,Fintype.sum_sum_type,blockPair,Matrix.one_apply,mul_sum,toBlocks₁₁]
end NNM
