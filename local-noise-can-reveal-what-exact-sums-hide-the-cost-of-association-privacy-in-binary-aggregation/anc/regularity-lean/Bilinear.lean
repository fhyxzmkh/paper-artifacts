import Geometry
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Paper
namespace Sprint
variable {T : ℕ} (F : Frame T) (p : Budget) (ht : 0 < T) (j : Fin T)

def A (z w : Row T) := pr (F.u j) z * pr (F.u j) w - pr (F.v j) z * pr (F.v j) w
def B (z w : Row T) := 19/(T:ℝ)*(Bpart F F.u z w + Bpart F F.v z w)

theorem K_eq (z w : Row T) : K F j z w = A F j z w + B F z w := by
  simp only [K,form,A,B,Bpart,pr,mul_add,Finset.sum_add_distrib]

theorem A_fixed (z : Row T) :
    ∑ w, W F p ht w * A F j z w ^ 2 =
    (pr (F.u j) z ^ 2 + pr (F.v j) z ^ 2) * (1/T) -
    (2*dot (F.u j) (F.v j)/(T:ℝ)^2) * (pr (F.u j) z * pr (F.v j) z) := by
  let u := F.u j
  let v := F.v j
  have e (w : Row T) : W F p ht w * A F j z w ^ 2 =
      pr u z ^ 2 * (W F p ht w * pr u w ^ 2) + pr v z ^ 2 * (W F p ht w * pr v w ^ 2) -
      (2 * pr u z * pr v z) * (W F p ht w * (pr u w * pr v w)) := by
    unfold u v A;ring
  simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,pr_sq,pr_iso]
  unfold u v;ring

theorem A_pair :
    ∑ z, W F p ht z * ∑ w, W F p ht w * A F j z w ^ 2 ≤ 2 / (T:ℝ)^2 := by
  let u := F.u j
  let v := F.v j
  have e (z : Row T) : W F p ht z * (∑ w, W F p ht w * A F j z w ^ 2) =
      (1/(T:ℝ)) * (W F p ht z * pr u z ^ 2 + W F p ht z * pr v z ^ 2) -
      (2 * dot u v/(T:ℝ)^2) * (W F p ht z * (pr u z * pr v z)) := by
    rw [A_fixed];unfold u v;ring
  simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,pr_sq,pr_iso]
  have h : 0 ≤ 2 * (dot u v / (T:ℝ)^2)^2 := by positivity
  convert sub_le_self (2/(T:ℝ)^2) h using 1
  ring

theorem A_bound (z : Row T) :
    ∑ w, W F p ht w * A F j z w ^ 2 ≤ 4 / (T:ℝ) := by
  have e (u : Row T) : pr u z ^ 2 ≤ 1 := by
    simpa [pr] using pow_le_pow_left₀ (abs_nonneg _) (abs_project ht u z) 2
  have g (w : Row T) : A F j z w ^ 2 ≤ 2 * (pr (F.u j) w^2 + pr (F.v j) w^2) := by
    unfold A
    nlinarith only [sq_nonneg (pr (F.u j) z * pr (F.u j) w + pr (F.v j) z * pr (F.v j) w),
      mul_le_mul_of_nonneg_right (e (F.u j)) (sq_nonneg (pr (F.u j) w)),
      mul_le_mul_of_nonneg_right (e (F.v j)) (sq_nonneg (pr (F.v j) w))]
  have hw (w : Row T) : 0 ≤ W F p ht w := avgpos _ _ _ _
  refine (Finset.sum_le_sum (s:=Finset.univ) fun w _ =>
    mul_le_mul_of_nonneg_left (g w) (hw w)).trans_eq ?_
  simp_rw [mul_left_comm (W F p ht _) (2:ℝ),← Finset.mul_sum]
  simp only [mul_add,Finset.sum_add_distrib,pr_sq]
  ring

theorem B_bound (z : Row T) :
    ∑ w, W F p ht w * B F z w ^ 2 ≤ 1444 / (T:ℝ)^3 := by
  have g (w : Row T) : B F z w ^ 2 ≤ (722/(T:ℝ)^2) *
      (Bpart F F.u z w ^ 2 + Bpart F F.v z w ^ 2) := by
    unfold B
    have h : 0 < (T:ℝ) := by exact_mod_cast ht
    field_simp
    nlinarith only [sq_nonneg (Bpart F F.u z w - Bpart F F.v z w)]
  have hw (w : Row T) : 0 ≤ W F p ht w := avgpos _ _ _ _
  refine (Finset.sum_le_sum (s:=Finset.univ) fun w _ =>
    mul_le_mul_of_nonneg_left (g w) (hw w)).trans_eq ?_
  simp_rw [mul_left_comm (W F p ht _) (722/(T:ℝ)^2),← Finset.mul_sum]
  simp only [mul_add,Finset.sum_add_distrib,B_iso F p ht F.hu F.hut,B_iso F p ht F.hv F.hvt]
  ring

#print axioms B_bound
end Sprint
