import RankOne
import RowVariance
open Matrix MeasureTheory
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
local notation "Mat" => Matrix I I ℝ
local notation "Rows" => (Fin n → I → ℝ)

def dropRow (x : Rows) (i : Fin n) : Rows := Function.update x i 0
def asCol (v : I → ℝ) : Matrix I Unit ℝ := Matrix.of fun j _ => v j

omit [Fintype I] [DecidableEq I] in
lemma split_gram (x : Rows) (i : Fin n) :
    (Matrix.of x)ᵀ * Matrix.of x =
      (Matrix.of (dropRow x i))ᵀ * Matrix.of (dropRow x i) + asCol (x i)*(asCol (x i))ᵀ := by
  ext j k
  simp only [Matrix.mul_apply,transpose_apply,Matrix.of_apply,Matrix.add_apply,asCol]
  have e (l : Fin n) : x l j * x l k =
      dropRow x i l j * dropRow x i l k + if i = l then x i j*x i k else 0 := by
    by_cases hi : i = l
    · subst l; simp [dropRow]
    · simp [dropRow,hi,Ne.symm hi]
  rw [Finset.sum_congr (s₁:=Finset.univ) rfl (fun l _ => e l)]
  simp [Finset.sum_add_distrib]

def ridge (t : ℝ) (x : Rows) : Mat := t^2 • (1:Mat) + (Matrix.of x)ᵀ * Matrix.of x

theorem trace_variance (μ : Measure (I → ℝ)) [IsProbabilityMeasure μ]
    {t M : ℝ} (ht : 0 < t) (B : Rows → Mat)
    (ir : ∀ x, ridge t x * B x = 1) (il : ∀ x, B x * ridge t x = 1)
    (sy : ∀ x, (B x)ᵀ = B x)
    (meas : Measurable (fun x => t * (B x).trace))
    (bd : ∀ x, ‖t * (B x).trace‖ ≤ M) :
    (∫ x, (t * (B x).trace)^2 ∂iid μ n) - (∫ x, t * (B x).trace ∂iid μ n)^2 ≤
      n * (1/t)^2 := by
  have remove (i : Fin n) (x : Rows) :
      t * (B (dropRow x i)).trace - t * (B x).trace ∈ Set.Icc (0:ℝ) (1/t) := by
    apply rank_one_trace (Matrix.of (dropRow x i)) (asCol (x i)) ht (ir _) _ (sy _)
    have h := il x
    unfold ridge at h
    rw [split_gram x i,← add_assoc] at h
    exact h
  rw [sub_le_iff_le_add]
  apply row_variance μ meas bd
  intro i x y hxy
  have he : dropRow x i = dropRow y i := by
    ext j k
    by_cases h : j = i
    · subst j; simp [dropRow]
    · simp [dropRow,h,hxy j h]
  have hx := remove i x
  rw [he] at hx
  have hy := remove i y
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

theorem inverse_trace_variance (μ : Measure (I → ℝ)) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (B : Rows → Mat)
    (ir : ∀ x, ridge t x * B x = 1) (il : ∀ x, B x * ridge t x = 1)
    (meas : Measurable (fun x => t * (B x).trace)) :
    (∫ x, (t * (B x).trace)^2 ∂iid μ n) - (∫ x, t * (B x).trace ∂iid μ n)^2 ≤
      n * (1/t)^2 := by
  have sy (x) : (B x)ᵀ = B x := by
    have rs : (ridge t x)ᵀ = ridge t x := by simp [ridge]
    have hi := congrArg Matrix.transpose (ir x)
    rw [transpose_mul,rs,transpose_one] at hi
    calc
      _ = (B x)ᵀ * (ridge t x * B x) := by rw [ir x,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,hi,Matrix.one_mul]
  apply trace_variance μ ht B ir il sy meas (M:=t * ((Fintype.card I:ℝ) * (1/t^2)))
  intro x
  have hj (j : I) : ‖B x j j‖ ≤ 1/t^2 := by
    let v : Matrix I Unit ℝ := Matrix.of fun k _ => if j=k then 1 else 0
    let Z := B x * v
    have h := ridge_quad (Matrix.of x) Z t
    change _ ≤ (Zᵀ * (ridge t x * Z)) () () at h
    have eq : ridge t x * Z = v := by
      unfold Z
      rw [← Matrix.mul_assoc,ir x,Matrix.one_mul]
    rw [eq] at h
    have hZ (k : I) : Z k () = B x k j := by simp [Z,v,Matrix.mul_apply]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,hZ,← sq] at h
    have hh : t^2 * (∑ k, (B x k j)^2) ≤ B x j j := by
      simpa [v] using h
    have hg := Finset.single_le_sum (f:=fun k => (B x k j)^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    have hc := (mul_le_mul_of_nonneg_left hg (sq_nonneg t)).trans hh
    have hn := (mul_nonneg (sq_nonneg t) (sq_nonneg _)).trans hc
    rw [Real.norm_of_nonneg hn,le_div_iff₀ (by positivity)]
    rcases hn.eq_or_lt with he|he
    · simp [← he]
    · apply le_of_mul_le_mul_left _ he
      linarith only [hc]
  rw [norm_mul,Real.norm_of_nonneg ht.le]
  apply mul_le_mul_of_nonneg_left _ ht.le
  exact (norm_sum_le _ _).trans (by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hj j))

end
end Polar

#print axioms Polar.split_gram
#print axioms Polar.trace_variance
#print axioms Polar.inverse_trace_variance
