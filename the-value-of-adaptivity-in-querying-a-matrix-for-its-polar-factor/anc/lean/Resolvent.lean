import Entry
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Mul
open Matrix Real MeasureTheory
open scoped Matrix.Norms.Operator
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ

def reg (t : ℝ) (X : Mat) := t^2 • (1:Mat) + Xᵀ*X
def res (t : ℝ) (X : Mat) := (reg t X)⁻¹
def flux (t : ℝ) (X : Mat) := X * res t X

variable {t : ℝ}

lemma reg_unit (ht : 0 < t) (X : Mat) : IsUnit (reg t X) := by
  have h : (Xᵀ*X).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
  exact ((PosDef.one.smul (by positivity : 0 < t^2)).add_posSemidef h).isUnit

lemma left_res (ht : 0 < t) (X : Mat) : res t X * reg t X = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (reg_unit ht X))

lemma right_res (ht : 0 < t) (X : Mat) : reg t X * res t X = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (reg_unit ht X))

lemma sym_res (ht : 0 < t) (X : Mat) : (res t X)ᵀ = res t X := by
  have h := congrArg Matrix.transpose (right_res ht X)
  rw [transpose_mul,show (reg t X)ᵀ = reg t X by simp [reg],transpose_one] at h
  calc
    _ = (res t X)ᵀ * (reg t X * res t X) := by rw [right_res ht,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,h,Matrix.one_mul]

lemma res_swap (ht : 0 < t) (X : Mat) :
    1-X*res t X*Xᵀ = t^2 • res t Xᵀ := by
  have step : reg t Xᵀ * X = X * reg t X := by
    simp [reg, Matrix.mul_assoc, mul_add,add_mul]
  have h : reg t Xᵀ * (1-X*res t X*Xᵀ) = t^2 • (1:Mat) := by
    rw [mul_sub,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,step,
      Matrix.mul_assoc X, right_res ht, Matrix.mul_one]
    simp [reg]
  have e := congrArg (fun A => res t Xᵀ * A) h
  simpa only [← Matrix.mul_assoc,left_res ht,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one] using e

lemma res_trace (ht : 0 < t) (X : Mat) : (res t Xᵀ).trace = (res t X).trace := by
  have h := congrArg Matrix.trace (res_swap ht X)
  rw [trace_sub,trace_mul_comm _ Xᵀ,← Matrix.mul_assoc,trace_smul,smul_eq_mul] at h
  have e := right_res ht X
  unfold reg at e
  rw [add_mul,Matrix.smul_mul,Matrix.one_mul] at e
  have g := congrArg Matrix.trace e
  rw [trace_add,trace_smul,smul_eq_mul] at g
  apply mul_left_cancel₀ (by positivity : t^2 ≠ 0)
  linarith only [h,g]

lemma diag_res (ht : 0 < t) (X : Mat) (j : I) :
    res t X j j ∈ Set.Icc (0:ℝ) (1/t^2) := by
  let B := res t X
  have eq : Xᵀ * X * B = 1 - t^2 • B := by
    have h := right_res ht X
    unfold reg at h
    rw [add_mul,Matrix.smul_mul,Matrix.one_mul,add_comm] at h
    exact eq_sub_of_add_eq h
  have h : (X*B)ᵀ*(X*B) = B - t^2 • (Bᵀ*B) := by
    rw [transpose_mul,show Bᵀ=B from sym_res ht X,← Matrix.mul_assoc,Matrix.mul_assoc B Xᵀ X,
        Matrix.mul_assoc,eq,mul_sub,Matrix.mul_one,Matrix.mul_smul]
  have hd := congrArg (fun A : Mat => A j j) h
  have h0 : 0 ≤ ((X*B)ᵀ*(X*B)) j j := by
    simp only [Matrix.mul_apply,transpose_apply,← sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hd] at h0
  simp only [Matrix.mul_apply,transpose_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,← sq] at h0
  have hg := Finset.single_le_sum (f:=fun i => (B i j)^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  have hc := (mul_le_mul_of_nonneg_left hg (sq_nonneg t)).trans (sub_nonneg.mp h0)
  have hn := (mul_nonneg (sq_nonneg t) (sq_nonneg _)).trans hc
  refine ⟨hn,?_⟩
  change B j j ≤ _
  rw [le_div_iff₀ (by positivity)]
  rcases hn.eq_or_lt with he|he
  · simp [← he]
  · apply le_of_mul_le_mul_left _ he
    linarith only [hc]

lemma flux_bound (ht : 0 < t) (X : Mat) (i j : I) :
    ‖flux t X i j‖ ≤ √(1/(4*t^2)) := by
  apply le_sqrt_of_sq_le
  rw [Real.norm_eq_abs,sq_abs]
  exact (Finset.single_le_sum (f:=fun k => (flux t X k j)^2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)).trans
    (column_bound ht (right_res ht X) (sym_res ht X) j)

lemma diff_res (ht : 0 < t) : Differentiable ℝ (res (I:=I) t) := by
  have tr : Differentiable ℝ (fun X : Mat => Xᵀ) :=
    (transposeLinearEquiv I I ℝ ℝ).toLinearMap.toContinuousLinearMap.differentiable
  have h : Differentiable ℝ (reg (I:=I) t) :=
    (differentiable_const _).add (tr.mul differentiable_id)
  unfold res
  simp_rw [nonsing_inv_eq_ringInverse]
  exact h.inverse (reg_unit ht)

lemma diff_flux (ht : 0 < t) : Differentiable ℝ (flux (I:=I) t) :=
  differentiable_id.mul (diff_res ht)

omit [DecidableEq I] in
lemma path_entry {X : ℝ → Mat} {J : Mat} {s : ℝ}
    (hX : HasDerivAt X J s) : DMat X J s := by
  intro i j
  exact (entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hX

theorem flux_partial (ht : 0 < t) {s a : ℝ} {i j : I} {X : ℝ → Mat}
    (hX : HasDerivAt X (single i j a) s) :
    HasDerivAt (fun y => flux t (X y) i j)
      (a * ((t * res t (X s)ᵀ i i) * (t * res t (X s) j j) - (flux t (X s) i j)^2)) s := by
  have hb := path_entry (((diff_res ht (X s)).comp s hX.differentiableAt).hasDerivAt)
  have hxt : DMat (fun y => (X y)ᵀ) (single i j a)ᵀ s :=
    fun k l => path_entry hX l k
  have ha : DMat (fun y => reg t (X y)) ((single i j a)ᵀ * X s + (X s)ᵀ * single i j a) s := by
    intro k l
    exact ((hxt.product (path_entry hX)) k l).const_add ((t^2 • (1:Mat)) k l)
  have h := resolvent_entry_deriv (path_entry hX) hb ha
    (fun y => right_res ht (X y)) (left_res ht (X s))
  simp only [Function.comp_apply] at h
  rw [res_swap ht,Matrix.smul_apply,smul_eq_mul] at h
  convert h using 1
  all_goals first | rfl | (unfold flux; ring)

end
end Polar

#print axioms Polar.reg_unit
#print axioms Polar.left_res
#print axioms Polar.right_res
#print axioms Polar.sym_res
#print axioms Polar.res_swap
#print axioms Polar.res_trace
#print axioms Polar.diag_res
#print axioms Polar.flux_bound
#print axioms Polar.diff_res
#print axioms Polar.diff_flux
#print axioms Polar.path_entry
#print axioms Polar.flux_partial
