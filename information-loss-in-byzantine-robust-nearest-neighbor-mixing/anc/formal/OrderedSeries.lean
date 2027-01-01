import OrderedTurn
import WeakFrame
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n p : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E]

def svList (X : Rows p E) : ℕ → ℝ :=
  padSeq (fun i => ‖(turn (ordered_turn X).choose X) i‖)

omit [FiniteDimensional ℝ E] in
lemma weak_pad (D : Rows p E) (o : orthRows D) :
    weakFrame p (padSeq (fun i => (rowPolar D) i)) := by
  intro i hi j hj
  have a := mem_range.mp hi
  have b := mem_range.mp hj
  simp only [padSeq,dite_eq_left a,dite_eq_left b,rowPolar,WithLp.ofLp_toLp]
  constructor
  · intro ne
    rw [real_inner_smul_left,real_inner_smul_right,o _ _ (fun e => ne (congrArg Fin.val e)),
      mul_zero,mul_zero]
  by_cases z : D ⟨i,a⟩ = 0
  · left; simp [z]
  right
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have nz := norm_ne_zero_iff.mpr z
  field_simp

theorem ordered_series (X : Rows p E) :
    Antitone (svList X) ∧ svList X p = 0 ∧
      ∃ (u : ℕ → EuclideanSpace ℝ (Fin p)) (v : ℕ → E),
      weakFrame p u ∧ weakFrame p v ∧ X = series p (svList X) u v rankRow := by
  let b := (ordered_turn X).choose
  obtain ⟨_,hb,o,ad⟩ := (ordered_turn X).choose_spec
  let Y := turn b X
  let U (i : Fin p) : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (b i)
  have hu : orthoCoeff b := (ordered_turn X).choose_spec.1
  refine ⟨pad_desc _ ad (fun i => norm_nonneg _),by simp [svList,padSeq],
    padSeq U,padSeq (fun i => (rowPolar Y) i),?_,weak_pad Y o,?_⟩
  · intro i hi j hj
    have a := mem_range.mp hi
    have c := mem_range.mp hj
    have e (l k : Fin p) : ⟪U l,U k⟫ = if l=k then 1 else 0 := by
      simpa [U,PiLp.inner_apply,mul_comm] using hu l k
    simp only [padSeq,dite_eq_left a,dite_eq_left c,e]
    exact ⟨fun ne => ite_eq_right (fun h => ne (congrArg Fin.val h)),Or.inr (by simp)⟩
  unfold series
  rw [←Fin.sum_univ_eq_sum_range]
  simp only [svList,pad_get]
  have inv : turn (flipCoeff b) Y = X := turn_inv _ hb X
  apply inv.symm.trans
  ext i
  change (∑ j, b j i • Y j) = (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin p => E) i) _
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  change b j i • Y j = ‖Y j‖ • (b j i • (‖Y j‖⁻¹ • Y j))
  by_cases z : Y j = 0
  · simp [z]
  rw [smul_comm,smul_inv_smul₀ (norm_ne_zero_iff.mpr z)]
end NNM
