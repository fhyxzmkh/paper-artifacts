import Faces
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Paper Sprint
namespace Positive
variable {T : ℕ}

def ip (a b : Fin T → ℝ) := ∑ i, a i * b i
def ten (a : Fin T → ℝ) (j : Fin T × Fin T × Fin T × Fin T) :=
  a j.1 * (a j.2.1 * (a j.2.2.1 * a j.2.2.2))

lemma ten_dot (a b : Fin T → ℝ) :
    ∑ j, ten a j * ten b j = (ip a b)^4 := by
  have e (j : Fin T × Fin T × Fin T × Fin T) :
      ten a j * ten b j = (a j.1 * b j.1) * ((a j.2.1*b j.2.1) *
       ((a j.2.2.1*b j.2.2.1)*(a j.2.2.2*b j.2.2.2))) := by unfold ten;ring
  simp only [e,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul,ip]
  ring

def tensorMean {I : Type} [Fintype I] (w : I → ℝ) (v : I → Fin T → ℝ)
    (j : Fin T × Fin T × Fin T × Fin T) := ∑ i, w i * ten (v i) j

lemma contract {I J : Type} [Fintype I] [Fintype J] (w : I → ℝ) (v : I → Fin T → ℝ)
    (p : J → ℝ) (u : J → Fin T → ℝ) :
    (∑ j, tensorMean w v j * tensorMean p u j) =
    ∑ a, w a * ∑ b, p b * ip (v a) (u b) ^ 4 := by
  simp only [tensorMean,Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← ten_dot,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

def signs (y : Row T) : Fin T → ℝ := fun t => sign (y t)

theorem projected_fourth (Q : Channel T) (H : Fin T → Fin T → ℝ)
    (hh : ∀ i, ∑ j, ip (H i) (H j) ^ 4 ≤ 1) :
    (∑ i, ∑ y, uniformAverage Q y * ip (H i) (signs y) ^ 4)^2 ≤
      (T:ℝ) * fourth Q := by
  let v := tensorMean (fun _ : Fin T => (1:ℝ)) H
  let u := tensorMean (uniformAverage Q) (@signs T)
  have e : (∑ j, v j * u j) =
      ∑ i, ∑ y, uniformAverage Q y * ip (H i) (signs y) ^ 4 := by
    simp only [v,u,contract,one_mul]
  have g : ∑ j, v j ^ 2 ≤ (T:ℝ) := by
    simp only [sq (v _),v,contract,one_mul]
    simpa using (Finset.sum_le_sum (s:=Finset.univ) fun i _ => hh i)
  have a : ∑ j, u j ^ 2 = fourth Q := by
    simp only [sq (u _),u,contract]
    rfl
  rw [← e,← a]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ v u).trans
    (mul_le_mul_of_nonneg_right g (by positivity))

lemma projection_rows (H : Fin T → Fin T → ℝ)
    (hh : ∀ i j, ip (H i) (H j) = H i j)
    (hd : ∀ i, H i i ≤ 1) :
    ∀ i, ∑ j, ip (H i) (H j) ^ 4 ≤ 1 := by
  intro i
  have e : (∑ j, H i j ^ 2) = H i i := by simp only [sq];exact hh i i
  simp only [hh]
  refine le_trans (b := ∑ j, H i j ^ 2) ?_ (e.le.trans (hd i))
  apply Finset.sum_le_sum
  intro j hj
  have g := (Finset.single_le_sum (f:=fun j => H i j^2) (fun _ _ => sq_nonneg _) hj).trans
    (e.le.trans (hd i))
  nlinarith only [mul_le_mul_of_nonneg_left g (sq_nonneg (H i j))]

#print axioms projected_fourth
#print axioms projection_rows
end Positive
