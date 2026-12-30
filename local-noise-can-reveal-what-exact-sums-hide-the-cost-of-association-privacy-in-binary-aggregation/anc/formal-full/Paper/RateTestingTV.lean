import Paper.HardCoordinateLemma
import Paper.Testing

set_option autoImplicit false

namespace Paper

theorem signSampleMass_oppositeTV_le (n : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    TV (signSampleMass n a) (signSampleMass n (-a)) ≤ Real.sqrt ((n : ℝ)*a^2) := by
  have ha' : -a ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have h01 : 0 ≤ 1 - a^2 := by
    have hprod := mul_nonneg (by linarith [ha.1] : 0 ≤ 1+a) (by linarith [ha.2] : 0 ≤ 1-a)
    nlinarith only [hprod]
  have h := TV_le_sqrt_one_sub_affinity_sq (signSampleMass n a) (signSampleMass n (-a))
    (signSampleMass_nonneg n ha) (signSampleMass_nonneg n ha') (signSampleMass_sum n a)
    (signSampleMass_sum n (-a))
  rw [affinity_signSampleMass_opposite n ha, ← pow_mul, mul_comm n 2, pow_mul,
    Real.sq_sqrt h01] at h
  refine h.trans (Real.sqrt_le_sqrt ?_)
  have hl (m : ℕ) : 1 - (m : ℝ)*a^2 ≤ (1-a^2)^m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Nat.cast_succ, pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih h01)
      change 1 - ((m : ℝ)+1)*a^2 ≤ (1 - (m : ℝ)*a^2) * (1 - a^2)
      rw [show (1 - (m : ℝ)*a^2) * (1-a^2) = (1-((m : ℝ)+1)*a^2)+(m : ℝ)*(a^2)^2 by ring]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) (sq_nonneg _))
  linarith only [hl n]

theorem TV_product_common {α β : Type*} [Fintype α] [Fintype β]
    (p q : α → ℝ) (r : β → ℝ) (hr : ∀ z, 0 ≤ r z) (hm : ∑ z, r z = 1) :
    TV (fun z : α × β => p z.1 * r z.2) (fun z : α × β => q z.1 * r z.2) = TV p q := by
  unfold TV
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [← sub_mul, abs_mul, abs_of_nonneg (hr _)]
  rw [← Finset.mul_sum, hm, mul_one]

end Paper
