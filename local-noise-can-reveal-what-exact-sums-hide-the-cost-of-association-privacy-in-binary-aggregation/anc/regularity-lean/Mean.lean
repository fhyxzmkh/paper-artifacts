import ProductLaw
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Paper
namespace Sprint
variable {T n : ℕ} (F : Frame T) (p : Budget) (ht : 0 < T)

lemma project_mean {Q : Channel T} {μ : ℝ} (hh : Calibrated Q (fun _ => μ)) (x u : Row T) :
    (∑ y, Q.weight x y * project u (signs y)) = μ * project u (signs x) := by
  simp only [project,signs,← mul_div_assoc,← Finset.sum_div,Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm (Q.weight x _) (sign (u i)),← Finset.mul_sum,(hh i).2 x]
  ring

lemma form_mean {Q : Channel T} {μ : ℝ} (hh : Calibrated Q (fun _ => μ)) (x : Row T)
    (j : Fin T) (s : Fin T → ℝ) :
    (∑ y, Q.weight x y * form F j (signs y) s) = μ * form F j (signs x) s := by
  have proj (u : Row T) :
      (∑ y, Q.weight x y * (project u (signs y) * project u s)) =
      μ * (project u (signs x) * project u s) := by
    simp only [← mul_assoc,← Finset.sum_mul,project_mean hh]
  unfold form
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,proj]
  have e (y : Row T) (r : ℝ) : Q.weight x y * (19/T*r) = 19/T*(Q.weight x y*r) := by ring
  simp_rw [e,← Finset.mul_sum]
  congr 1
  congr 1
  all_goals
    rw [mul_left_comm μ (19/T : ℝ)]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [mul_left_comm (Q.weight x _) (F.tau i),← Finset.mul_sum,proj]
    ring

theorem off_mean (x : Paper.Matrix n T) (j : Fin T) :
    E (channel F p ht) x (off F j) = (p.a/(50*T))^2 * off F j x := by
  unfold off
  rw [E_sum _ _ _ (fun i y => ∑ l, if i=l then (0:ℝ) else form F j (signs (y i)) (signs (y l))),
      Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [E_sum _ _ _ (fun l y => if i=l then (0:ℝ) else form F j (signs (y i)) (signs (y l))),
      Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  by_cases he : i=l
  · simp only [he,ite_true,E_const,mul_zero]
  simp only [ite_eq_right he]
  rw [E_two _ _ he (fun z w => form F j (signs z) (signs w))]
  have e (z : Row T) :
      (∑ w, (channel F p ht).weight (x l) w * form F j (signs z) (signs w)) =
      p.a/(50*T) * form F j (signs z) (signs (x l)) := by
    simp_rw [form_symm F j (signs z)]
    exact form_mean F (calibrated F p ht) _ _ _
  simp_rw [e,mul_left_comm ((channel F p ht).weight (x i) _) (p.a/(50*T)),← Finset.mul_sum]
  rw [form_mean F (calibrated F p ht)]
  ring

theorem statistic_mean (x : Paper.Matrix n T) (j : Fin T) :
    expect (channel F p ht) x (statistic F j) =
    ((931/1000)*p.a/T) * (∑ i, sign (x i j)) + (p.a/(50*T))^2 * off F j x := by
  rw [expect_eq_sum_outputWeight]
  simp_rw [decompose]
  change E _ _ (fun y => (∑ i, score F j (y i)) + off F j y) = _
  rw [E_add,off_mean,E_sum _ _ _ (fun i y => score F j (y i)),Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (E_one _ _ i (score F j)).trans (scoreMean F p ht _ j)

#print axioms statistic_mean
end Sprint
