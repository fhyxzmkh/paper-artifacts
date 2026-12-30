import Overlap
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Paper
namespace Sprint
variable {T : ℕ} (F : Frame T) (p : Budget) (ht : 0 < T)

lemma atom_low (i : Fin T) (y : Row T)
    (hy : y = F.u i ∨ y = neg (F.u i) ∨ y = F.v i ∨ y = neg (F.v i)) :
    49 / (200 * (T:ℝ)) ≤ uniformAverage (channel F p ht) y := by
  rw [average,wt]
  simp only [zero_mul,add_zero,one_mul]
  have nn (z : Row T) : 0 ≤ atom z y := by unfold atom; split_ifs <;> norm_num
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  apply le_mul_of_one_le_right (by positivity)
  refine le_trans ?_ (Finset.single_le_sum (f := fun l => atom (F.u l) y + atom (F.v l) y)
    (fun l _ => add_nonneg (nn _) (nn _)) (Finset.mem_univ i))
  simp only [atom]
  split_ifs <;> first | norm_num1; done | grind

theorem densityLower :
    (49/50:ℝ)^2 * 2^T / (4*T) ≤ densityL2 (channel F p ht) ^ 2 := by
  let w := uniformAverage (channel F p ht)
  let x : Row T := fun _ => true
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  have hc := cardPos T
  have hcard : (Fintype.card (Row T) : ℝ) = 2^T := by simp [Row]
  have av (y : Row T) : w y = wt F 0 x y := by unfold w; rw [average]; simp [wt]
  have lo : (49/50:ℝ)^2/(4*T) ≤ ∑ y, w y ^ 2 := by
    have e (y : Row T) : w y ^ 2 = wt F 0 x y * w y := by rw [sq,← av]
    simp_rw [e]
    rw [orient]
    simp only [zero_mul,add_zero,one_mul,zero_div]
    refine le_add_of_le_of_nonneg ?_ (div_nonneg (Finset.sum_nonneg fun y _ => avgpos F p ht y)
      (by positivity))
    have l := atom_low F p ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ)
      fun i _ => add_le_add (add_le_add (l i _ (.inl rfl)) (l i _ (.inr (.inl rfl))))
        (add_le_add (l i _ (.inr (.inr (.inl rfl)))) (l i _ (.inr (.inr (.inr rfl))))))
      (by positivity))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply le_of_eq
    field_simp
    ring
  rw [densityL2, Real.sq_sqrt (by positivity)]
  simp only [uniformOutputDensity, mul_pow, ← Finset.mul_sum]
  rw [← hcard]
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lo (sq_nonneg _)) hc.le)
  apply le_of_eq
  field_simp

#print axioms densityLower
end Sprint
