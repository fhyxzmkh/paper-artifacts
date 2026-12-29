import CutGeometry
open Unitary Matrix Real Finset MeasureTheory ProbabilityTheory
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ

structure Trim (R Q : Mat) : Prop extends Cut Q where
  lost : 2*(1-Q).trace ≤ ((1-Q)*R).trace
  cap : ∀ W : Mat, ((Q*W)*(Q*W)ᵀ*R).trace ≤ 2*fsq W

theorem make_trim {R : Mat} (h : R.IsHermitian) : ∃ Q : Mat, Trim R Q := by
  let U := h.eigenvectorUnitary
  let φ := conjStarAlgAut ℝ _ U
  let a := h.eigenvalues
  let s (i : I) : ℝ := if a i ≤ 2 then 1 else 0
  let Q := φ (diagonal s)
  have e : R = φ (diagonal a) := by
    simpa only [RCLike.ofReal_real_eq_id,Function.comp_def,id_eq] using h.spectral_theorem
  have sy : Qᵀ = Q := by
    rw [← conjTranspose_eq_transpose_of_trivial,← star_eq_conjTranspose]
    unfold Q
    rw [← map_star,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,diagonal_transpose]
  have idm : Q*Q=Q := by
    unfold Q
    rw [← map_mul,diagonal_mul_diagonal]
    have he : (fun i => s i * s i) = s := by ext i;unfold s;split <;> norm_num
    rw [he]
  refine ⟨Q,⟨⟨sy,idm⟩,?_,?_⟩⟩
  · let c (i : I) := 1 - s i
    have eq : 1-Q = φ (diagonal c) := by
      have ec : diagonal c = (1:Mat) - diagonal s := by
        rw [← diagonal_one,← diagonal_sub]
      rw [ec,map_sub,map_one]
    rw [eq,e,← map_mul,unitary_trace,unitary_trace,diagonal_mul_diagonal,trace_diagonal,
      trace_diagonal,Finset.mul_sum]
    apply sum_le_sum
    intro i _
    unfold c s
    split <;> linarith

  · intro W
    let Z := φ.symm (W*Wᵀ)
    have zpos : Z.PosSemidef := by
      unfold Z φ
      rw [conjStarAlgAut_symm_apply,← conjTranspose_eq_transpose_of_trivial W]
      exact (posSemidef_self_mul_conjTranspose W).conjTranspose_mul_mul_same _
    have tr : fsq W = Z.trace := by
      rw [fsq,trace_mul_comm,← unitary_trace U Z]
      exact congrArg Matrix.trace (φ.apply_symm_apply (W*Wᵀ)).symm
    have cyc : ((Q*W)*(Q*W)ᵀ*R).trace = ((Q*R*Q)*(W*Wᵀ)).trace := by
      rw [transpose_mul,sy,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle]
      simp only [Matrix.mul_assoc]
      rw [trace_mul_comm Q]
      simp only [Matrix.mul_assoc]
    rw [cyc,tr,show W*Wᵀ = φ Z from (φ.apply_symm_apply _).symm]
    conv_lhs => rw [e,show Q=φ (diagonal s) from rfl,← map_mul,← map_mul,← map_mul,
      unitary_trace,diagonal_mul_diagonal,diagonal_mul_diagonal]
    rw [trace,trace,Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [diag_apply,diag_apply,diagonal_mul]
    apply mul_le_mul_of_nonneg_right _ zpos.diag_nonneg
    unfold s
    split <;> linarith

end
end Polar

#print axioms Polar.make_trim
