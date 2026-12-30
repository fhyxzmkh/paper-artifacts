import Pairs
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open Paper
namespace Sprint
variable {T n : ℕ} (F : Frame T) (p : Budget) (ht : 0 < T) (j : Fin T)

def linShift (Q : Channel T) (x : Paper.Matrix n T) (i : Fin n) (z : Row T) :=
  ∑ l, if i=l then 0 else 2 * mx F j Q x l z

lemma lin_eq (Q : Channel T) (x : Paper.Matrix n T) (i : Fin n) (z : Row T) :
    lin F j Q x i z = A F j z z + (B F z z + linShift F j Q x i z) := by
  rw [← add_assoc,← K_eq]
  have d (l : Fin n) : (if i=l then K F j z z else 2*mx F j Q x l z) =
      (if i=l then K F j z z else 0) + (if i=l then 0 else 2*mx F j Q x l z) := by
    split <;> simp
  simp only [lin,d,Finset.sum_add_distrib,Fintype.sum_ite_eq,linShift]

lemma mx_eq (x : Paper.Matrix n T) (l : Fin n) (z : Row T) :
    mx F j (channel F p ht) x l z = p.a/(50*T) * K F j (x l) z := by
  unfold mx
  simp_rw [Ksym F j z]
  exact form_mean F (calibrated F p ht) _ _ _

lemma sum_square (u : Fin n → ℝ) :
    (∑ i, u i)^2 ≤ (n:ℝ) * ∑ i, u i^2 := by
  have e := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ => (1:ℝ)) u
  simpa using e

lemma shift_bound (hT : (10:ℝ)^12 ≤ T) (fh : (n:ℝ)/T ≤ 1001/100000)
    (x : Paper.Matrix n T) (i : Fin n) :
    ∑ z, (channel F p ht).weight (x i) z * linShift F j (channel F p ht) x i z ^ 2 ≤
      4/100000000/T := by
  let Q := channel F p ht
  let q := Q.weight (x i)
  let t (l : Fin n) (z : Row T) := if i=l then (0:ℝ) else 2 * mx F j Q x l z
  have e (l : Fin n) :
      ∑ z, q z * t l z ^ 2 ≤ (2*(p.a/(50*T)))^2 * (6/(T:ℝ)) := by
    by_cases he : i=l
    · simp only [t,he,ite_true,zero_pow (by decide : 2 ≠ 0),mul_zero,Finset.sum_const_zero]
      positivity
    have g (z : Row T) : q z * t l z ^ 2 =
        (2*(p.a/(50*T)))^2 * (q z * K F j (x l) z ^ 2) := by
      rw [show t l z = 2 * mx F j (channel F p ht) x l z from ite_eq_right he,mx_eq];ring
    simp only [g,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (K_fixed F p ht j hT _ _) (by positivity)
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  calc
    _ ≤ ∑ z, (n:ℝ) * ∑ l, q z * t l z ^ 2 := by
      apply Finset.sum_le_sum
      intro z _
      rw [← Finset.mul_sum,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (sum_square (fun l => t l z)) (Q.nonneg _ _)
    _ = (n:ℝ)*∑ l, ∑ z, q z * t l z ^ 2 := by rw [← Finset.mul_sum,Finset.sum_comm]
    _ ≤ (n:ℝ)*∑ _l : Fin n, (2*(p.a/(50*T)))^2 * (6/(T:ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => e l) (by positivity)
    _ = (24/2500)*((n:ℝ)/T)^2*p.a^2/T := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ h.le
      have g := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)/T) fh 2
      have b := pow_le_pow_left₀ p.pos.le p.small 2
      linarith only [mul_le_mul g b (sq_nonneg _) (by norm_num)]

#print axioms shift_bound
end Sprint
