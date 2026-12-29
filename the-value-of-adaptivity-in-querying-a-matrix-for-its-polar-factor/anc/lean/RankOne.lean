import Projectors
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Matrix
namespace Polar
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ
local notation "Col" => Matrix I Unit ℝ

lemma gram_nn (Y : Matrix J Unit ℝ) : 0 ≤ (Yᵀ * Y) () () := by
  simp only [Matrix.mul_apply,transpose_apply,← sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma ridge_quad (X : Matrix J I ℝ) (Z : Col) (t : ℝ) :
    t^2 * (Zᵀ*Z) () () ≤ (Zᵀ * ((t^2 • (1:Mat) + Xᵀ*X) * Z)) () () := by
  have e : Zᵀ * (Xᵀ * X * Z) = (X*Z)ᵀ * (X*Z) := by
    simp only [transpose_mul,Matrix.mul_assoc]
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_smul,e,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul]
  exact le_add_of_nonneg_right (gram_nn _)

/-- Change of the scaled trace when one row is added. The other rows
need not be Gaussian, nor is a bound on the added row needed. -/
theorem rank_one_trace (X : Matrix J I ℝ) (v : Col) {t : ℝ} (ht : 0 < t)
    {R S : Mat} (ir : (t^2 • (1:Mat) + Xᵀ * X) * R = 1)
    (isl : S * (t^2 • (1:Mat) + Xᵀ * X + v*vᵀ) = 1)
    (sym : Rᵀ = R) :
    t * R.trace - t * S.trace ∈ Set.Icc (0:ℝ) (1/t) := by
  let A := t^2 • (1:Mat) + Xᵀ * X
  let Z := R * v
  let q := (vᵀ * Z) () ()
  have az : A*Z = v := by unfold Z; rw [← Matrix.mul_assoc,show A * R = 1 from ir,Matrix.one_mul]
  have hq : t^2 * (Zᵀ*Z) () () ≤ q := by
    have h := ridge_quad X Z t
    change _ ≤ (Zᵀ * (A * Z)) () () at h
    have ev : (Zᵀ*v) () () = q := by
      simp [q,Matrix.mul_apply,mul_comm]
    rw [az,ev] at h
    exact h
  have nq : 0 ≤ q := (mul_nonneg (sq_nonneg t) (gram_nn Z)).trans hq
  have eq : R - S = S * v * Zᵀ := by
    have h := congrArg (fun B : Mat => B * R) isl
    change S * (A+v*vᵀ) * R = 1 * R at h
    rw [Matrix.one_mul,Matrix.mul_assoc,Matrix.add_mul,show A*R=1 from ir,Matrix.mul_add,Matrix.mul_one,
      Matrix.mul_assoc,← Matrix.mul_assoc S v] at h
    unfold Z
    rw [transpose_mul,sym]
    exact sub_eq_of_eq_add' h.symm
  have zz : Z = (1+q) • (S*v) := by
    have he : vᵀ*Z = q • (1:Matrix Unit Unit ℝ) := by
      ext i j
      cases i; cases j; simp [q]
    have h := congrArg (fun B : Mat => B * Z) isl
    change S * (A+v*vᵀ) * Z = 1 * Z at h
    rw [Matrix.one_mul,Matrix.mul_assoc,Matrix.add_mul,az,Matrix.mul_assoc,he,
      Matrix.mul_smul,Matrix.mul_one,Matrix.mul_add,Matrix.mul_smul] at h
    rw [add_smul,one_smul]
    exact h.symm
  have tr : (1+q) * (R.trace - S.trace) = (Zᵀ*Z) () () := by
    rw [← trace_sub,eq,← smul_eq_mul,← trace_smul,← Matrix.smul_mul,← zz,trace_mul_comm]
    simp [Matrix.trace]
  have pos : 0 < 1+q := by positivity
  have nn : 0 ≤ R.trace - S.trace := nonneg_of_mul_nonneg_right (tr.symm ▸ gram_nn Z) pos
  rw [← mul_sub]
  exact ⟨mul_nonneg ht.le nn,by
    rw [le_div_iff₀ ht]
    rw [← tr] at hq
    apply le_of_mul_le_mul_left _ pos
    linarith only [hq]⟩

end
end Polar

#print axioms Polar.gram_nn
#print axioms Polar.ridge_quad
#print axioms Polar.rank_one_trace
