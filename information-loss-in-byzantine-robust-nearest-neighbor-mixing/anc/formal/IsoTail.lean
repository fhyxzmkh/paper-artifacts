import IsoHead
open Matrix Finset
noncomputable section
namespace NNM

abbrev Tiny := Sq (Fin 1 ⊕ Fin 1)
def tiny (x y : ℝ) : Tiny := extendSq 1 (x • 1) y
lemma tiny_diff (x y u v : ℝ) : tiny x y - tiny u v = tiny (x-u) (y-v) := by
  unfold tiny
  rw [extend_sub,sub_smul]

lemma tiny_size (x y : ℝ) :
    energy (tiny x y) = x^2+y^2 ∧ nuclear (tiny x y) = |x|+|y| := by
  unfold tiny
  rw [extend_energy,best_unique (extend_best _ _ _),unit_best]
  simp [energy,trace,smul_smul,sq]

variable {ι : Type} [DecidableEq ι]
def tips (D U : Finset ι) (i : ι) : Tiny :=
  if i ∈ U then tiny 0 (1/2) else if i ∈ D then tiny (1/2) 0 else tiny (-1/2) 0

lemma tips_center (H D U : Finset ι) (dis : ∀ i ∈ H, i ∉ U) (sub : D ⊆ H)
    (h : 0 < (H.card:ℝ)) :
    center H (tips D U) = tiny ((2*D.card-(H.card:ℝ))/(2*H.card)) 0 := by
  let x (i : ι) : ℝ := if i ∈ D then 1/2 else -1/2
  have e : center H (tips D U) = center H (fun i => tiny (x i) 0) := by
    unfold center
    congr 1
    exact sum_congr rfl fun i hi => by simp [tips,x,dis i hi]; split <;> rfl
  have t := two H D sub x (-1/2) (1/2) (fun i hi => ite_eq_right (mem_sdiff.mp hi).2)
    (fun i hi => ite_eq_left hi)
  rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)] at t
  rw [e]
  unfold tiny
  rw [extend_center]
  simp only [center,←sum_smul,smul_smul,t,sum_const_zero,mul_zero]
  congr 2
  field_simp
  <;> ring

lemma iso_dist (P : ℕ) (p : 0 < P) (D U : Finset ι) (a b s : ℝ)
    (hs : s^2=1) (i j : ι) :
    let X := doubleX P U (tips D U) a b s
    Real.sqrt (energy (X i-X j)) = distBlock D U (Real.sqrt (1/2+b^2+(b-2*a)^2)) i j := by
  dsimp only [doubleX]
  rw [twin_energy _ p,←mul_sub,mul_pow,hs,one_mul]
  by_cases u : i ∈ U <;> by_cases v : j ∈ U <;>
    by_cases d : i ∈ D <;> by_cases e : j ∈ D <;>
    simp only [tips,sig,distBlock,level,u,v,d,e,ite_true,ite_false,tiny_diff,
      (tiny_size _ _).1] <;> norm_num <;> congr 1 <;> ring
end NNM
