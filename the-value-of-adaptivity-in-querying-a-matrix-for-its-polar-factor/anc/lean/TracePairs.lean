import Posterior
open Matrix MeasureTheory ProbabilityTheory Finset Real
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ

omit [DecidableEq I] in
lemma frob_pos (A : Mat) : 0 ≤ (Aᵀ*A).trace := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_self_nonneg _

lemma cubic_trace (A B : Mat) :
    ((A+B)^3).trace = (A^3).trace + (B^3).trace +
      3*((A^2*B).trace + (B^2*A).trace) := by
  have h (X Y : Mat) : (X*Y*X).trace = (X*X*Y).trace := trace_mul_cycle _ _ _
  have g (X Y : Mat) : (Y*X*X).trace = (X*X*Y).trace :=
    (trace_mul_cycle _ _ _).trans (h X Y)
  simp only [pow_succ,pow_zero,Matrix.one_mul,add_mul,mul_add,trace_add]
  rw [h A B, h B A, g A B, g B A]
  ring

lemma square_trace (A B : Mat) :
    ((A+B)^2).trace = (A^2).trace + (B^2).trace + 2*(A*B).trace := by
  simp only [sq,add_mul,mul_add,trace_add,trace_mul_comm B A]
  ring

lemma anticommutator (A B : Mat) (ha : Aᵀ=A) (hb : Bᵀ=B) :
    ((A*B+B*A)^2).trace ≤ 4*(A^2*B^2).trace := by
  have h := frob_pos (A*B-B*A)
  simp only [transpose_sub, transpose_mul,ha,hb,sub_mul,mul_sub,trace_sub] at h
  have eq (X Y : Mat) : (X*Y*(Y*X)).trace = (X^2*Y^2).trace := by
    rw [← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,
      Matrix.mul_assoc (X*X),sq,sq]
  rw [square_trace,eq A B]
  rw [eq B A,eq A B,trace_mul_comm (B^2) (A^2)] at h
  simp only [sq] at *
  linarith

lemma weighted_anti (A B : Mat) (ha : Aᵀ=A) (hb : Bᵀ=B) :
    ((A*B+B*A)^2*A^2).trace ≤ 4*(A^4*B^2).trace := by
  have h := frob_pos ((A*B-B*A)*A)
  have g := frob_pos (A^2*B-B*A^2)
  simp only [transpose_sub,transpose_mul,transpose_pow,ha,hb,sub_mul,mul_sub,trace_sub] at h g
  have e (U V : Mat) : (A*U*(V*A)).trace = (U*V*A^2).trace := by
    simp only [Matrix.mul_assoc,sq]
    rw [trace_mul_comm A]
    simp only [Matrix.mul_assoc]
  simp only [e] at h
  have e1 : (A*B*(B*A)*A^2).trace = (A^4*B^2).trace := by
    rw [trace_mul_cycle, Matrix.mul_assoc (A^2), ← Matrix.mul_assoc (A*B) B A,
      ← Matrix.mul_assoc, trace_mul_cycle]
    simp only [pow_succ,pow_zero,Matrix.one_mul,Matrix.mul_assoc]
  have e2 : (B*A*(A*B)*A^2).trace = (B*A^2*(B*A^2)).trace := by
    simp only [sq,Matrix.mul_assoc]
  have e3 : (A^2*B*(B*A^2)).trace = (A^4*B^2).trace := by
    rw [← Matrix.mul_assoc,trace_mul_cycle]
    simp only [pow_succ,pow_zero,Matrix.one_mul,Matrix.mul_assoc]
  have e4 : (B*A^2*(A^2*B)).trace = (A^4*B^2).trace := by
    rw [trace_mul_comm, e3]
  have e5 : (A^2*B*(A^2*B)).trace = (B*A^2*(B*A^2)).trace := by
    rw [← Matrix.mul_assoc,trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [e3,e4,e5] at g
  rw [e1,e2] at h
  rw [sq,add_mul,mul_add,mul_add,add_mul,add_mul,add_mul,trace_add,trace_add,trace_add,e1,e2]
  linarith

lemma signed_squares (A B : Mat) :
    (A+B)^2 = (A^2+B^2)+(A*B+B*A) ∧ (A-B)^2 = (A^2+B^2)-(A*B+B*A) := by
  simp only [sq,add_mul,mul_add,sub_mul,mul_sub]
  constructor <;> abel

theorem pair_four (A B : Mat) (ha : Aᵀ=A) (hb : Bᵀ=B) :
    ((A+B)^4).trace + ((A-B)^4).trace ≤
      2*((A^4).trace + (B^4).trace) + 6*((A^2*B^2).trace+(B^2*A^2).trace) := by
  have h := anticommutator A B ha hb
  rw [trace_mul_comm (B^2),pow_mul (A+B) 2 2,pow_mul (A-B) 2 2,
    (signed_squares A B).1,(signed_squares A B).2,sub_eq_add_neg,square_trace,square_trace _ (-_),
    neg_sq, mul_neg,trace_neg,square_trace,pow_mul A 2 2,pow_mul B 2 2]
  linarith

theorem pair_six (A B : Mat) (ha : Aᵀ=A) (hb : Bᵀ=B) :
    ((A+B)^6).trace + ((A-B)^6).trace ≤
      2*((A^6).trace + (B^6).trace) + 30*((A^4*B^2).trace+(B^4*A^2).trace) := by
  have h := weighted_anti A B ha hb
  have g := weighted_anti B A hb ha
  rw [add_comm (B*A)] at g
  rw [show (6:ℕ)=2*3 by rfl,pow_mul,pow_mul,(signed_squares A B).1,
    (signed_squares A B).2,sub_eq_add_neg,cubic_trace,cubic_trace _ (-_),
    neg_sq,show (-(A*B+B*A))^3 = -((A*B+B*A)^3) by rw [pow_succ,neg_sq,mul_neg,← pow_succ], mul_neg,trace_neg,trace_neg,cubic_trace,
    mul_add ((A*B+B*A)^2),trace_add (((A*B+B*A)^2)*A^2)]
  simp only [← pow_mul]
  change _ ≤ 2*((A^6).trace+(B^6).trace) + 30*((A^4*B^2).trace+(B^4*A^2).trace)
  norm_num at *
  linarith

end
end Polar

#print axioms Polar.frob_pos
#print axioms Polar.cubic_trace
#print axioms Polar.square_trace
#print axioms Polar.anticommutator
#print axioms Polar.weighted_anti
#print axioms Polar.signed_squares
#print axioms Polar.pair_four
#print axioms Polar.pair_six
