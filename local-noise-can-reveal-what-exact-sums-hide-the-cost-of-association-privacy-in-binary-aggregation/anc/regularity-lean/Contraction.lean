import Reduction
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Paper
namespace Sprint
variable {T n : ℕ} (F : Frame T) (j : Fin T) (Q : Channel T) (x : Paper.Matrix n T)

lemma center_le (r : Row T) (g : Row T → ℝ) :
    ∑ z, Q.weight r z * (g z - ∑ w, Q.weight r w * g w)^2 ≤
    ∑ z, Q.weight r z * (g z)^2 := by
  let m := ∑ w, Q.weight r w * g w
  have h (z : Row T) : Q.weight r z * (g z - m)^2 =
      Q.weight r z * (g z)^2 - 2*m*(Q.weight r z * g z) + m^2 * Q.weight r z := by ring
  change (∑ z, Q.weight r z * (g z - m)^2) ≤ _
  simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Q.mass]
  unfold m
  nlinarith [sq_nonneg (∑ w, Q.weight r w * g w)]

theorem rect_le (i l : Fin n) :
    ∑ z, Q.weight (x i) z * ∑ w, Q.weight (x l) w * rect F j Q x i l z w ^ 2 ≤
    ∑ z, Q.weight (x i) z * ∑ w, Q.weight (x l) w * K F j z w ^ 2 := by
  let g (z w : Row T) := K F j z w - mx F j Q x l z
  have e (z w : Row T) : rect F j Q x i l z w =
      g z w - ∑ t, Q.weight (x i) t * g t w := by
    have f (t : Row T) : K F j t w = K F j w t := Ksym _ _ _ _
    simp only [g,rect,mul_sub,Finset.sum_sub_distrib]
    have h : (∑ t, Q.weight (x i) t * K F j t w) = mx F j Q x i w :=
      Finset.sum_congr rfl fun t _ => by rw [f t]
    rw [h]
    unfold cm mx
    ring
  have c (a : Row T → Row T → ℝ) :
      (∑ z, Q.weight (x i) z * ∑ w, Q.weight (x l) w * a z w^2) =
      ∑ w, Q.weight (x l) w * ∑ z, Q.weight (x i) z * a z w^2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine le_trans (b := ∑ z, Q.weight (x i) z * ∑ w, Q.weight (x l) w * g z w ^ 2) ?_ ?_
  · rw [c (rect F j Q x i l),c g]
    simp_rw [e]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
      (center_le Q (x i) (fun z => g z w)) (Q.nonneg _ _)
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (center_le Q (x l) (K F j z)) (Q.nonneg _ _)

#print axioms rect_le
end Sprint
