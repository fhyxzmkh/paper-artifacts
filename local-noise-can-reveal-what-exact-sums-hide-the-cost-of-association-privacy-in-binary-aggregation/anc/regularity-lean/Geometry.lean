import Contraction
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open Paper
namespace Sprint
variable {T : ℕ} (F : Frame T) (p : Budget) (ht : 0 < T)

def pr (u y : Row T) := project u (signs y)
def W (y : Row T) := uniformAverage (channel F p ht) y

theorem dom (x y : Row T) : (channel F p ht).weight x y ≤ 6/5 * W F p ht y := by
  have u := affine F (-p.a) (-1) x y y
  rw [neg_mul_neg, mul_one,sub_neg_eq_add] at u
  change wt F p.a x y ≤ _
  rw [u,W,average]
  refine le_trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.pos.le) (wt_pos F ht _ _ (by norm_num)))) ?_
  exact mul_le_mul_of_nonneg_right (by linarith [p.small]) (wt_pos F ht _ _ (by norm_num))

lemma pr_dot (u y : Row T) : pr u y = dot u y / T := rfl

theorem pr_iso (u v : Row T) :
    ∑ z, W F p ht z * (pr u z * pr v z) = dot u v / (T:ℝ)^2 := by
  simp only [pr_dot,div_mul_div_comm,← sq]
  simp only [← mul_div_assoc,← Finset.sum_div]
  congr 1
  simp only [dot,Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  have e (k : Fin T) :
      (∑ z, W F p ht z * (sign (u i)*sign (z i)*(sign (v k)*sign (z k)))) =
      sign (u i)*sign (v k)*(if i=k then 1 else 0) := by
    rw [← isotropic F p ht, Finset.mul_sum]
    unfold W
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp [e,mul_ite]

theorem pr_sq (u : Row T) :
    ∑ z, W F p ht z * pr u z ^ 2 = 1 / (T:ℝ) := by
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  simp only [sq,pr_iso,dot_self]
  field_simp

include ht in
theorem parseval {u : Book T} (hu : ortho (trn u)) (z : Row T) :
    ∑ i, pr (u i) z ^ 2 = 1 := by
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  simp only [pr_dot,div_pow,← Finset.sum_div]
  rw [div_eq_iff (by positivity : (T:ℝ)^2 ≠ 0),one_mul]
  have e (k l : Fin T) : (∑ i, sign (u i k)*sign (u i l)) =
      if k=l then (T:ℝ) else 0 := hu k l
  have g (k l : Fin T) :
      (∑ i, sign (u i k) * sign (z k) * (sign (u i l) * sign (z l))) =
      sign (z k) * sign (z l) * (if k=l then (T:ℝ) else 0) := by
    rw [← e,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have d (k : Fin T) : sign (z k) * sign (z k) = 1 := by cases z k <;> norm_num [sign]
  simp only [dot,sq,Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => enter [2,k]; rw [Finset.sum_comm]
  simp [g,mul_ite,d]

def Bpart (u : Book T) (z w : Row T) :=
   ∑ i, F.tau i * (pr (u i) z * pr (u i) w)

theorem B_iso {u : Book T} (hu : ortho u) (hu' : ortho (trn u)) (z : Row T) :
    ∑ w, W F p ht w * Bpart F u z w ^ 2 = 1 / (T:ℝ) := by
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  have g (i l : Fin T) :
      (∑ w, W F p ht w * (F.tau i * (pr (u i) z * pr (u i) w) *
          (F.tau l * (pr (u l) z * pr (u l) w)))) =
      if i=l then pr (u i) z ^ 2 / T else 0 := by
    calc
      _ = (F.tau i * F.tau l * pr (u i) z * pr (u l) z) *
          ∑ w, W F p ht w * (pr (u i) w * pr (u l) w) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [pr_iso,hu]
        by_cases e : i=l
        · subst l; rw [← sq,F.unit]; simp only [ite_true];field_simp
        · simp [e]
  simp only [Bpart,sq,Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => enter [2,i];rw [Finset.sum_comm]
  simp only [g,Fintype.sum_ite_eq,← Finset.sum_div,parseval ht hu']

#print axioms B_iso
end Sprint
