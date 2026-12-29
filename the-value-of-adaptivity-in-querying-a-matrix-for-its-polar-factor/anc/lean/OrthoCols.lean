import EigKernel
open InnerProductSpace
open Unitary Matrix Real Finset MeasureTheory ProbabilityTheory
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ

local notation "Col" => EuclideanSpace ℝ I
def colV (X : Mat) (i : I) : Col := WithLp.toLp 2 (fun j => X j i)
omit [DecidableEq I] in
lemma col_dot (X Y : Mat) (i j : I) :
    ⟪colV X i,colV Y j⟫_ℝ = (Xᵀ*Y) i j := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,colV,Matrix.mul_apply]

omit [DecidableEq I] in
lemma complete_system (X : Mat) (off : ∀ i j, i ≠ j → (Xᵀ*X) i j = 0) :
    ∃ b : OrthonormalBasis I ℝ Col, ∀ i, ⟪b i,colV X i⟫_ℝ = ‖colV X i‖ := by
  classical
  let S := {i | colV X i ≠ 0}
  let v := fun i => (‖colV X i‖)⁻¹ • colV X i
  have hv : Orthonormal ℝ (S.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪v i.val,v j.val⟫_ℝ = _
    unfold v
    rw [real_inner_smul_left,real_inner_smul_right]
    split
    · rename_i he
      subst j
      have hp := norm_ne_zero_iff.mpr (show colV X i.val ≠ 0 from i.property)
      rw [real_inner_self_eq_norm_sq]
      field_simp
    · rename_i he
      rw [col_dot,off _ _ (fun h => he (Subtype.ext h)),mul_zero,mul_zero]
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (ι:=I) (𝕜:=ℝ) (E:=Col) (v:=v) (s:=S) finrank_euclideanSpace hv
  refine ⟨b,?_⟩
  intro i
  by_cases h : colV X i = 0
  · simp [h]
  rw [hb i h]
  unfold v
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
  have h0 := norm_ne_zero_iff.mpr h
  field_simp

theorem complete_cols (X : Mat) (off : ∀ i j, i ≠ j → (Xᵀ*X) i j = 0) :
    ∃ V : Mat, Vᵀ*V=1 ∧ ∀ i, ⟪colV V i,colV X i⟫_ℝ = ‖colV X i‖ := by
  obtain ⟨b,hb⟩ := complete_system X off
  let V := Matrix.of (fun i j => b j i)
  have e (j : I) : colV V j = b j := by ext; rfl
  refine ⟨V,?_,?_⟩
  · ext i j
    rw [← col_dot,e,e,orthonormal_iff_ite.mp b.orthonormal,Matrix.one_apply]
  intro i
  rw [e,hb]

theorem gram_basis (X : Mat) : ∃ U : Mat, Uᵀ*U=1 ∧ U*Uᵀ=1 ∧
    (X*U)ᵀ*(X*U) = diagonal (fun i => sv X i ^ 2) := by
  let h := (posSemidef_conjTranspose_mul_self X).isHermitian
  let U := h.eigenvectorUnitary
  have a : (U.val)ᵀ * U.val = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial];exact U.property.1
  have b : U.val * (U.val)ᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial];exact U.property.2
  refine ⟨U.val,a,b,?_⟩
  have e : Xᵀ*X = U.val * diagonal (fun i => sv X i ^ 2) * (U.val)ᵀ := by
    have ht := h.spectral_theorem
    rw [conjStarAlgAut_apply,star_eq_conjTranspose] at ht
    simp only [sv_sq]
    simp only [RCLike.ofReal_real_eq_id,Function.comp_def,id_eq] at ht
    rw [← conjTranspose_eq_transpose_of_trivial X,← conjTranspose_eq_transpose_of_trivial U.val]
    exact ht
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᵀ,e,
    Matrix.mul_assoc _ (U.val)ᵀ,a,mul_one,← Matrix.mul_assoc,a,one_mul]

def matContraction (W : Mat) :=
  ∀ v : I → ℝ, (∑ i, (∑ j, W i j * v j)^2) ≤ ∑ i, (v i)^2

theorem orthogonal_dominates (X W : Mat) (hw : matContraction W) :
    ∃ O : Mat, Oᵀ*O=1 ∧ (Wᵀ*X).trace ≤ (Oᵀ*X).trace := by
  obtain ⟨U,a,b,e⟩ := gram_basis X
  obtain ⟨V,hv,h⟩ := complete_cols (X*U)
    (fun i j hij => by rw [e,diagonal_apply_ne _ hij])
  have h1 (i : I) : ‖colV (W*U) i‖ ≤ 1 := by
    have hi : ∑ j, U j i ^ 2 = 1 := by
      have u := congrArg (fun M : Mat => M i i) a
      simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply_eq,sq] using u
    have o := hw (fun j => U j i)
    rw [hi] at o
    have g : ‖colV (W*U) i‖^2 ≤ 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact o
    nlinarith
  have h2 : ((W*U)ᵀ*(X*U)).trace ≤ (Vᵀ*(X*U)).trace := by
    apply sum_le_sum
    intro i _
    rw [diag_apply,diag_apply,← col_dot,← col_dot,h]
    exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (h1 i))
  refine ⟨V*Uᵀ,?_,?_⟩
  · rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc Vᵀ,hv,one_mul,b]
  · rw [transpose_mul,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,b,one_mul] at h2
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,trace_mul_comm U,Matrix.mul_assoc Vᵀ]
    exact h2

end
end Polar

#print axioms Polar.col_dot
#print axioms Polar.complete_system
#print axioms Polar.complete_cols
#print axioms Polar.gram_basis
#print axioms Polar.orthogonal_dominates
