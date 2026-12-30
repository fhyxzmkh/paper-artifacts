import Mean
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Paper
namespace Sprint
variable {T n : ℕ} (F : Frame T) (p : Budget) (ht : 0 < T)

include ht in
theorem abs_project (u x : Row T) : |project u (signs x)| ≤ 1 := by
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  change |dot u x / T| ≤ 1
  rw [abs_div,abs_of_pos h,div_le_iff₀ h,one_mul]
  exact dot_le _ _

include ht in
theorem abs_form (x y : Row T) (j : Fin T) : |form F j (signs x) (signs y)| ≤ 40 := by
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  let c (u : Row T) := project u (signs x) * project u (signs y)
  have hc (u : Row T) : |c u| ≤ 1 := by
    unfold c; rw [abs_mul]
    exact (mul_le_mul (abs_project ht u x) (abs_project ht u y)
       (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hb (i : Fin T) : |F.tau i * (c (F.u i) + c (F.v i))| ≤ 2 := by
    have hu : |F.tau i| = 1 := by nlinarith [sq_abs (F.tau i),F.unit i,abs_nonneg (F.tau i)]
    rw [abs_mul,hu,one_mul]
    exact (abs_add_le _ _).trans ((add_le_add (hc _) (hc _)).trans (by norm_num))
  unfold form
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (show (0:ℝ)<19/T by positivity)]
  refine (add_le_add ((abs_sub _ _).trans (add_le_add (hc _) (hc _)))
    (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun i _ => hb i))) (by positivity))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  linarith

include ht in
theorem abs_off (x : Paper.Matrix n T) (j : Fin T) :
    |off F j x| ≤ 40 * (n:ℝ)^2 := by
  unfold off
  have e (i l : Fin n) : |if i=l then (0:ℝ) else form F j (signs (x i)) (signs (x l))| ≤ 40 := by
    split
    · norm_num
    · exact abs_form F ht _ _ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => e i l)).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem bias_bound (x : Paper.Matrix n T) (j : Fin T) :
    |expect (channel F p ht) x (statistic F j) - ((931/1000)*p.a/T) * (∑ i, sign (x i j))|
       ≤ 2/125 * p.a^2 * ((n:ℝ)/T)^2 := by
  rw [statistic_mean,add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (abs_off F ht x j) (sq_nonneg _)).trans_eq (by ring)

#print axioms bias_bound
end Sprint
