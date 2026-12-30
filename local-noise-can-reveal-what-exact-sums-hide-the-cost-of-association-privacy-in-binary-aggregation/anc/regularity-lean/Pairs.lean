import Bilinear
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open Paper
namespace Sprint
variable {T n : ℕ} (F : Frame T) (p : Budget) (ht : 0 < T) (j : Fin T)

theorem young (r s : ℝ) : (r+s)^2 ≤ 1001/1000*r^2 + 1001*s^2 := by
  nlinarith only [sq_nonneg (r-1000*s)]

def upper (z : Row T) :=
  6/5 * (1001/1000 * (∑ w, W F p ht w * A F j z w ^ 2) + 1001 * (1444/(T:ℝ)^3))

lemma K_upper (x z : Row T) :
    ∑ w, (channel F p ht).weight x w * K F j z w ^ 2 ≤ upper F p ht j z := by
  have hw (w : Row T) : 0 ≤ W F p ht w := avgpos _ _ _ _
  have g (w : Row T) : (channel F p ht).weight x w * K F j z w ^ 2 ≤
      6/5 * (1001/1000 * (W F p ht w * A F j z w ^ 2) +
         1001 * (W F p ht w * B F z w ^ 2)) := by
    rw [K_eq]
    refine (mul_le_mul (dom F p ht x w) (young _ _) (sq_nonneg _)
      (mul_nonneg (by norm_num) (hw w))).trans_eq (by ring)
  apply (Finset.sum_le_sum fun w _ => g w).trans
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,upper]
  gcongr
  exact B_bound F p ht z

theorem K_fixed (hT : (10:ℝ)^12 ≤ T) (x z : Row T) :
    ∑ w, (channel F p ht).weight x w * K F j z w ^ 2 ≤ 6/(T:ℝ) := by
  refine (K_upper F p ht j x z).trans ?_
  unfold upper
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  have e : 1444/(T:ℝ)^3 ≤ 1/1000000/T := by
    field_simp
    nlinarith
  simp only [div_eq_mul_inv] at e ⊢
  have ha := A_bound F p ht j z
  simp only [div_eq_mul_inv] at ha
  linarith only [ha,e,show 0 < (T:ℝ)⁻¹ by positivity]

theorem K_pair (hT : (10:ℝ)^12 ≤ T) (x y : Row T) :
    ∑ z, (channel F p ht).weight x z * ∑ w, (channel F p ht).weight y w * K F j z w ^ 2 ≤
      289/100/(T:ℝ)^2 := by
  have hw (w : Row T) : 0 ≤ W F p ht w := avgpos _ _ _ _
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  have g (z : Row T) := mul_le_mul (dom F p ht x z) (K_upper F p ht j y z)
    (Finset.sum_nonneg fun w _ => mul_nonneg ((channel F p ht).nonneg _ _) (sq_nonneg _))
    (mul_nonneg (by norm_num) (hw z))
  apply (Finset.sum_le_sum fun z _ => g z).trans
  have e (z : Row T) : (6/5 * W F p ht z) * upper F p ht j z =
      (36/25)*(1001/1000)*(W F p ht z*(∑ w, W F p ht w * A F j z w ^ 2)) +
       ((36/25)*1001*(1444/(T:ℝ)^3))*W F p ht z := by unfold upper;ring
  have massw : ∑ z, W F p ht z = 1 := avgmass F p ht
  simp only [e,Finset.sum_add_distrib,← Finset.mul_sum,massw,mul_one]
  have e1 : 1444/(T:ℝ)^3 ≤ 1/1000000/(T:ℝ)^2 := by field_simp;linarith
  have ha := A_pair F p ht j
  simp only [div_eq_mul_inv] at ha e1 ⊢
  linarith only [ha,e1,show 0 < ((T:ℝ)^2)⁻¹ by positivity]

theorem pair_bound (hT : (10:ℝ)^12 ≤ T) : Pair F (channel F p ht) n := by
  intro k x i l _
  exact (rect_le F k _ x i l).trans (K_pair F p ht k hT _ _)

#print axioms pair_bound
end Sprint
