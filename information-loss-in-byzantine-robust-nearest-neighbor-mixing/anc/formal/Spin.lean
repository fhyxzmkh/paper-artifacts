import IsoHead
open Matrix Finset
noncomputable section
namespace NNM

def spin (x y : ℝ) : Sq (Fin 2) := !![x/2,-y/100;y/2,x/100]

lemma spin_diff (x y u v : ℝ) : spin x y - spin u v = spin (x-u) (y-v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin] <;> ring

lemma spin_gram (x y : ℝ) :
    (spin x y)ᵀ * spin x y = !![(x^2+y^2)/4,0;0,(x^2+y^2)/10000] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

lemma spin_energy (x y : ℝ) : energy (spin x y) = (2501/10000)*(x^2+y^2) := by
  rw [energy,spin_gram]
  simp [trace,Fin.sum_univ_two]
  ring

lemma spin_unit (x y : ℝ) (h : x^2+y^2=1) : IsUnit (spin x y) := by
  rw [isUnit_iff_isUnit_det,Matrix.det_fin_two]
  simp [spin,isUnit_iff_ne_zero]
  intro e
  linarith

lemma col_two (A : Sq (Fin 2)) (a : A ∈ ballSq (Fin 2)) (j : Fin 2) :
    (A 0 j)^2+(A 1 j)^2 ≤ 1 := by
  have h := a (fun i => if i=j then 1 else 0)
  simp [mulVec,dotProduct,ite_pow] at h
  exact h

lemma cs_two (x y a b : ℝ) (h : x^2+y^2=1) (p : a^2+b^2 ≤ 1) :
    x*a+y*b ≤ 1 := by nlinarith [sq_nonneg (x-a),sq_nonneg (y-b)]

lemma spin_gain (x y : ℝ) (A : Sq (Fin 2)) (h : A ∈ ballSq (Fin 2)) (p : x^2+y^2=1) :
    gain (spin x y) A ≤ 51/100 := by
  have l := cs_two x y _ _ p (col_two A h 0)
  have r := cs_two (-y) x _ _ (by nlinarith) (col_two A h 1)
  simp [gain,spin,Fin.sum_univ_two]
  linarith

lemma spin_norm (x y : ℝ) : nuclear (spin x y) = 51/100 * Real.sqrt (x^2+y^2) := by
  by_cases h : x^2+y^2=0
  · have a : x=0 := by nlinarith
    have b : y=0 := by nlinarith
    have e : spin x y = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [spin,a,b]
    rw [e,h,Real.sqrt_zero,mul_zero]
    exact best_unique ⟨⟨0,zero_sq,by simp [gain]⟩,by intros; simp [gain]⟩
  let r := Real.sqrt (x^2+y^2)
  have pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h))
  let u := x/r
  let v := y/r
  have p : u^2+v^2=1 := by
    unfold u v
    rw [div_pow,div_pow,←add_div,show r^2=x^2+y^2 from Real.sq_sqrt (by positivity),div_self h]
  have e (A : Sq (Fin 2)) : gain (spin x y) A = gain (spin u v) A * r := by
    simp [gain,spin,Fin.sum_univ_two,u,v]
    field_simp
  apply best_unique
  constructor
  · refine ⟨!![u,-v;v,u],?_,?_⟩
    · intro z
      simp [mulVec,dotProduct,Fin.sum_univ_two]
      apply le_of_eq
      linear_combination ((z 0)^2+(z 1)^2)*p
    rw [e]
    congr 1
    simp [gain,spin,Fin.sum_univ_two]
    nlinarith
  intro A hA
  rw [e]
  exact mul_le_mul_of_nonneg_right (spin_gain _ _ _ hA p) pos.le
end NNM
