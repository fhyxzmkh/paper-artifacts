import Jacobi
open Matrix MeasureTheory Real Finset
open scoped Matrix.Norms.Operator
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ
local notation "Arr" => (I → I → ℝ)

def heatGrad (t : ℝ) (J X : Mat) := 2*(Jᵀ * flux t X).trace
def heatHess (t : ℝ) (J X : Mat) :=
  2*((Jᵀ*(t^2 • res t Xᵀ)*J*res t X).trace - (((flux t X)ᵀ * J)^2).trace)

variable {t : ℝ}

lemma res_bound (ht : 0 < t) (X : Mat) (i j : I) :
    ‖res t X i j‖ ≤ √((1/t^2)/t^2) := by
  let B := res t X
  have eq : Xᵀ * X * B = 1 - t^2 • B := by
    have h := right_res ht X
    unfold reg at h
    rw [add_mul,Matrix.smul_mul,Matrix.one_mul,add_comm] at h
    exact eq_sub_of_add_eq h
  have h : (X*B)ᵀ*(X*B) = B - t^2 • (Bᵀ*B) := by
    rw [transpose_mul,show Bᵀ=B from sym_res ht X,← Matrix.mul_assoc,Matrix.mul_assoc B Xᵀ X,
        Matrix.mul_assoc,eq,mul_sub,Matrix.mul_one,Matrix.mul_smul]
  have h0 : 0 ≤ ((X*B)ᵀ*(X*B)) j j := by
    simp only [Matrix.mul_apply,transpose_apply,← sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [h] at h0
  simp only [Matrix.mul_apply,transpose_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,← sq] at h0
  have hg := Finset.single_le_sum (f:=fun k => (B k j)^2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  apply le_sqrt_of_sq_le
  rw [Real.norm_eq_abs,sq_abs,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_left hg (sq_nonneg t)).trans
    ((sub_nonneg.mp h0).trans (diag_res ht X j).2)

lemma c_first (ht : 0 < t) (J : Mat) : Continuous (heatGrad t J) :=
  continuous_const.mul (continuous_const.mul (diff_flux ht).continuous).matrix_trace

lemma c_second (ht : 0 < t) (J : Mat) : Continuous (heatHess t J) := by
  have fr := (diff_flux (I:=I) ht).continuous
  have br := (diff_res (I:=I) ht).continuous
  have ar : Continuous (fun X : Mat => res t Xᵀ) := br.comp continuous_id.matrix_transpose
  unfold heatHess
  fun_prop

def cubeMat (C : ℝ) : Set Arr := Set.Icc (fun _ _ => -C) (fun _ _ => C)

omit [Fintype I] [DecidableEq I] in
lemma in_cube {C : ℝ} (X : Mat) (h : ∀ i j, ‖X i j‖ ≤ C) :
    (fun i j => X i j) ∈ cubeMat C := by
  have hh (i j) := abs_le.mp (show |X i j| ≤ C from h i j)
  exact ⟨fun i j => (hh i j).1,fun i j => (hh i j).2⟩

set_option maxHeartbeats 650000 in
theorem line_bounds (ht : 0 < t) (J : Mat) :
    ∃ C : ℝ, ∀ X, ‖heatGrad t J X‖ ≤ C ∧ ‖heatHess t J X‖ ≤ C := by
  let R := cubeMat (I:=I) (√((1/t^2)/t^2))
  let F := cubeMat (I:=I) (√(1/(4*t^2)))
  have kr : IsCompact R := isCompact_Icc
  have kf : IsCompact F := isCompact_Icc
  let g := fun y : Arr × Arr × Arr =>
    ‖2*(Jᵀ*Matrix.of y.1).trace‖ +
    ‖2*((Jᵀ*(t^2 • Matrix.of y.2.1)*J*Matrix.of y.2.2).trace -
      (((Matrix.of y.1)ᵀ * J)^2).trace)‖
  have cg : Continuous g := by
    have co : Continuous (fun x : Arr => Matrix.of x) := continuous_matrixOf.mpr continuous_id
    unfold g
    fun_prop
  obtain ⟨C,hC⟩ := (kf.prod (kr.prod kr)).exists_bound_of_continuousOn cg.continuousOn
  refine ⟨C,fun X => ?_⟩
  have hh : ‖‖heatGrad t J X‖ + ‖heatHess t J X‖‖ ≤ C :=
    hC (fun i j => flux t X i j, fun i j => res t Xᵀ i j, fun i j => res t X i j)
      ⟨in_cube (flux t X) (flux_bound ht X),in_cube (res t Xᵀ) (res_bound ht Xᵀ),
        in_cube (res t X) (res_bound ht X)⟩
  rw [Real.norm_of_nonneg (by positivity)] at hh
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hh,
    (le_add_of_nonneg_left (norm_nonneg _)).trans hh⟩

end
end Polar

#print axioms Polar.res_bound
#print axioms Polar.c_first
#print axioms Polar.c_second
#print axioms Polar.in_cube
#print axioms Polar.line_bounds
