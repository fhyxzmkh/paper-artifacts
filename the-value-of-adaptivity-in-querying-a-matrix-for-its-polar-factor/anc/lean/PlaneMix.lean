import GaussianRotation
import MatrixBounds
import GaussianTrace
open Matrix Real MeasureTheory Finset
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ

def mix (i j : I) : Mat := Matrix.of fun r c =>
  if r=i then (if c=i then √2/2 else 0)+(if c=j then √2/2 else 0)
  else if r=j then (if c=i then √2/2 else 0)-(if c=j then √2/2 else 0)
  else if c=r then 1 else 0

lemma mix_rows (i j : I) (X : Mat) (r c : I) :
    (mix i j * X) r c =
    if r=i then √2/2 * X i c + √2/2 * X j c else
      if r=j then √2/2 * X i c - √2/2 * X j c else X r c := by
  by_cases h : r=i
  · simp [Matrix.mul_apply,mix,h,add_mul,sum_add_distrib]
  · by_cases g : r=j
    · simp [Matrix.mul_apply,mix,g,sub_mul,sum_sub_distrib,show j ≠ i from g ▸ h]
    · simp [Matrix.mul_apply,mix,h,g]

lemma mix_orth {i j : I} (h : i ≠ j) : mix i j * (mix i j)ᵀ = 1 := by
  ext r c
  rw [mix_rows,transpose_apply,transpose_apply,transpose_apply]
  have h2 := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  by_cases hr : r=i
  · subst r
    by_cases hc : c=i
    · subst c; simp [mix,h,h.symm]; nlinarith
    by_cases hc' : c=j
    · subst c; simp [mix,h,h.symm]
    simp [mix,hc,hc',Ne.symm hc,Ne.symm hc']
  by_cases hr' : r=j
  · subst r
    by_cases hc : c=i
    · subst c; simp [mix,h,h.symm]
    by_cases hc' : c=j
    · subst c; simp [mix,h,h.symm]; nlinarith
    simp [mix,hc,hc',Ne.symm hc,Ne.symm hc',h.symm]
  by_cases hc : c=i
  · subst c; simp [mix,hr,hr']
  by_cases hc' : c=j
  · subst c; simp [mix,h.symm,hr,hr']
  simp [mix,hc,hc',hr,hr',Matrix.one_apply]

lemma mix_entry {i j : I} (h : i ≠ j) (A : Mat) (ha : Aᵀ=A) :
    2*(mix i j * A * (mix i j)ᵀ) i j = A i i - A j j := by
  have hh : (mix i j * A * (mix i j)ᵀ) i j =
      (mix i j * (mix i j * A)ᵀ) j i := by
    rw [← transpose_apply (mix i j * A * (mix i j)ᵀ),transpose_mul,transpose_transpose]
  have hs : A j i = A i j := by rw [← transpose_apply A i j,ha]
  rw [hh,mix_rows,ite_eq_right h.symm,ite_eq_left rfl,transpose_apply,transpose_apply,
    mix_rows,mix_rows,ite_eq_left rfl,ite_eq_left rfl,hs]
  ring_nf
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

lemma rotate_res {t : ℝ} (ht : 0 < t) (U X : Mat) (hu : U*Uᵀ=1) :
    res t (X*Uᵀ) = U * res t X * Uᵀ := by
  have hv : Uᵀ*U=1 := mul_eq_one_comm.mp hu
  have e : reg t (X*Uᵀ) = U * reg t X * Uᵀ := by
    simp only [reg,transpose_mul,transpose_transpose,mul_add,add_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_one,hu,Matrix.mul_assoc]
  have h : reg t (X*Uᵀ) * (U * res t X * Uᵀ) = 1 := by
    rw [e]
    calc
      _ = U*(reg t X*(Uᵀ*U)*res t X)*Uᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hv,Matrix.mul_one,right_res ht,Matrix.mul_one,hu]
  calc
    _ = res t (X*Uᵀ) * (reg t (X*Uᵀ) * (U * res t X * Uᵀ)) := by rw [h,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,left_res ht,Matrix.one_mul]

end
end Polar

#print axioms Polar.mix_rows
#print axioms Polar.mix_orth
#print axioms Polar.mix_entry
#print axioms Polar.rotate_res
