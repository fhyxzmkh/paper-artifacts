import Moments
import Risk
import Density
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Paper
namespace Sprint
variable {T n : ℕ} (F : Frame T) (p : Budget) (ht : 0 < T)

def Single (Q : Channel T) (n : ℕ) : Prop :=
  ∀ (j : Fin T) (x : Paper.Matrix n T) (i : Fin n),
    ∑ z, Q.weight (x i) z * centerLin F j Q x i z ^ 2 ≤ 1031/1000/T

def Pair (Q : Channel T) (n : ℕ) : Prop :=
  ∀ (j : Fin T) (x : Paper.Matrix n T) (i l : Fin n), i ≠ l →
    ∑ z, Q.weight (x i) z * ∑ w, Q.weight (x l) w * rect F j Q x i l z w ^ 2 ≤
      289/100/(T:ℝ)^2

theorem variance_of_rows {Q : Channel T} (hd : Single F Q n) (hp : Pair F Q n)
    (fh : (n:ℝ)/T ≤ 1001/100000) (j : Fin T) (x : Paper.Matrix n T) :
    V F Q x j ≤ 109/10000 := by
  rw [V,quadratic_variance]
  let B (i l : Fin n) : ℝ :=
    (if i=l then (1031:ℝ)/1000/T else 0) + 2*(289/100/(T:ℝ)^2)
  refine le_trans (b := ∑ i, ∑ l, B i l) ?_ ?_
  · apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro l _
    by_cases h : i=l
    · simp only [B,h,ite_true]
      exact le_add_of_le_of_nonneg (hd j x l) (by positivity)
    simp only [B,ite_eq_right h,zero_add]
    exact mul_le_mul_of_nonneg_left (hp j x i l h) (by norm_num)
  simp only [B,Finset.sum_add_distrib,Fintype.sum_ite_eq,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)/T) fh 2
  rw [div_pow] at hsq
  calc
    _ = (1031/1000)*((n:ℝ)/T) + (578/100)*((n:ℝ)^2/T^2) := by ring
    _ ≤ _ := by linarith

theorem risk_of_rows (hn : 0 < n)
    (fl : 999/100000 ≤ (n:ℝ)/T) (fh : (n:ℝ)/T ≤ 1001/100000)
    (hd : Single F (channel F p ht) n) (hp : Pair F (channel F p ht) n) :
    4 * jointRisk n (channel F p ht) ≤ 1-79/10000*p.a^2 :=
  risk_of_variance F p ht hn fl fh (variance_of_rows F hd hp fh)

#print axioms risk_of_rows
end Sprint
