import BatchCov
open Unitary Matrix Real Finset MeasureTheory ProbabilityTheory
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ

def fsq (X : Mat) := (Xᵀ*X).trace
def testG (B X : Mat) := (B*(Xᵀ*X)).trace

structure Cut (Q : Mat) : Prop where
  sym : Qᵀ = Q
  idem : Q * Q = Q

lemma Cut.compl {Q : Mat} (h : Cut Q) : Cut (1-Q) :=
  ⟨by simp [h.sym],by rw [sub_mul,one_mul,mul_sub,mul_one,h.idem,sub_self,sub_zero]⟩

omit [DecidableEq I] in
lemma fsq_sum (X : Mat) : fsq X = ∑ i, ∑ j, X i j ^ 2 := by
  simp only [fsq,trace,diag_apply,Matrix.mul_apply,transpose_apply,sq]
  rw [sum_comm]

omit [DecidableEq I] in
lemma fsq_pos (X : Mat) : 0 ≤ fsq X := frob_pos _

omit [DecidableEq I] in
lemma fsq_trans (X : Mat) : fsq Xᵀ = fsq X := by
  rw [fsq,transpose_transpose,trace_mul_comm];rfl

omit [DecidableEq I] in
lemma fsq_mul (X W : Mat) : fsq (X*W) = testG (W*Wᵀ) X := by
  rw [fsq,transpose_mul,trace_mul_cycle,testG,← Matrix.mul_assoc (W*Wᵀ),trace_mul_comm _ X]
  simp only [Matrix.mul_assoc]

omit [DecidableEq I] in
lemma fsq_right {Q : Mat} (h : Cut Q) (X : Mat) : fsq (X*Q) = testG Q X := by
  rw [fsq_mul,h.sym,h.idem]

lemma fsq_split {Q : Mat} (h : Cut Q) (X : Mat) :
    fsq (X*Q) + fsq (X*(1-Q)) = fsq X := by
  rw [fsq_right h,fsq_right h.compl,testG,testG,sub_mul,one_mul,trace_sub,add_sub_cancel,fsq]

lemma Cut.right {Q : Mat} (h : Cut Q) (X : Mat) : fsq (X*Q) ≤ fsq X := by
  linarith only [fsq_pos (X*(1-Q)),fsq_split h X]

lemma Cut.left {Q : Mat} (h : Cut Q) (X : Mat) : fsq (Q*X) ≤ fsq X := by
  simpa only [← fsq_trans (Q*X),transpose_mul,h.sym,fsq_trans X] using h.right Xᵀ

omit [DecidableEq I] in
lemma frob_cs (X Y : Mat) :
    |(Xᵀ*Y).trace| ≤ √(fsq X)*√(fsq Y) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i : I × I => X i.1 i.2)
    (fun i : I × I => Y i.1 i.2)
  simp only [Fintype.sum_prod_type] at h
  rw [← sqrt_mul (fsq_pos X)]
  apply le_sqrt_of_sq_le
  rw [sq_abs,fsq_sum,fsq_sum]
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply]
  rw [sum_comm (f:=fun i j => X j i * Y j i)]
  exact h

lemma fsq_orth {B : Mat} (h : B*Bᵀ=1) (X : Mat) : fsq (X*B) = fsq X := by
  rw [fsq_mul,h,testG,one_mul];rfl

lemma test_bound {B : Mat} (h : Bᵀ*B=1) (X Y : Mat) :
    |(B*(Xᵀ*Y)).trace| ≤ √(fsq X)*√(fsq Y) := by
  simpa only [transpose_mul,transpose_transpose, Matrix.mul_assoc,
    fsq_orth (show Bᵀ*(Bᵀ)ᵀ=1 by rw [transpose_transpose,h])] using frob_cs (X*Bᵀ) Y

lemma test_diag {B : Mat} (h : Bᵀ*B=1) (X : Mat) :
    |testG B X| ≤ fsq X := by
  simpa only [testG,← sq,sq_sqrt (fsq_pos X)] using test_bound h X X

omit [DecidableEq I] in
lemma test_left_split {P : Mat} (h : Cut P) (X B : Mat) :
    testG B (P*X) = (B*(Xᵀ*(P*X))).trace := by
  rw [testG,transpose_mul,h.sym, Matrix.mul_assoc Xᵀ,← Matrix.mul_assoc P P,h.idem]

lemma left_partition {P : Mat} (h : Cut P) (X B : Mat) :
    testG B (P*X) + testG B ((1-P)*X) = testG B X := by
  rw [test_left_split h,test_left_split h.compl,← trace_add,← mul_add,← mul_add,
      ← add_mul,add_sub_cancel,one_mul];rfl

lemma left_energy {P : Mat} (h : Cut P) (X : Mat) :
    fsq (P*X) + fsq ((1-P)*X) = fsq X := by
  simpa only [testG,one_mul,fsq] using left_partition h X 1

lemma sign_trace {S : Mat} (h : S.IsHermitian) :
    ∃ B : Mat, Bᵀ*B=1 ∧ (B*S).trace = eigAbs h 1 := by
  let U := h.eigenvectorUnitary
  let φ := conjStarAlgAut ℝ _ U
  let a := h.eigenvalues
  let s (i : I) : ℝ := if 0 ≤ a i then 1 else -1
  have e : S = φ (diagonal a) := by
    simpa only [RCLike.ofReal_real_eq_id,Function.comp_def,id_eq] using h.spectral_theorem
  refine ⟨φ (diagonal s),?_,?_⟩
  · rw [← conjTranspose_eq_transpose_of_trivial,← star_eq_conjTranspose,← map_star,
      star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,diagonal_transpose,
      ← map_mul,diagonal_mul_diagonal]
    have he : (fun i => s i * s i) = fun _ => (1:ℝ) := by
      ext i; unfold s;split <;> norm_num
    rw [he,diagonal_one,map_one]
  · conv_lhs => rw [e,← map_mul,unitary_trace,diagonal_mul_diagonal,trace_diagonal]
    apply sum_congr rfl
    intro i _
    change s i * a i = |a i|^1
    unfold s
    split <;> rename_i ht
    · rw [one_mul,pow_one,abs_of_nonneg ht]
    · rw [neg_one_mul,pow_one,abs_of_neg (lt_of_not_ge ht)]

end
end Polar

#print axioms Polar.Cut.compl
#print axioms Polar.fsq_sum
#print axioms Polar.fsq_pos
#print axioms Polar.fsq_trans
#print axioms Polar.fsq_mul
#print axioms Polar.fsq_right
#print axioms Polar.fsq_split
#print axioms Polar.Cut.right
#print axioms Polar.Cut.left
#print axioms Polar.frob_cs
#print axioms Polar.fsq_orth
#print axioms Polar.test_bound
#print axioms Polar.test_diag
#print axioms Polar.test_left_split
#print axioms Polar.left_partition
#print axioms Polar.left_energy
#print axioms Polar.sign_trace
