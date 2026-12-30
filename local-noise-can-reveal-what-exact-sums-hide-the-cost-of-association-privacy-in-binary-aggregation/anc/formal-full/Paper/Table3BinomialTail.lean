import Paper.BinomialSmoothing

set_option autoImplicit false

namespace Paper.ScalarRisk

private theorem exp_neg_three_quarters_le_half : Real.exp (-(3 / 4 : ℝ)) ≤ 1 / 2 := by
  rw [Real.exp_neg]
  have h : 2 ≤ Real.exp (3 / 4 : ℝ) := by
    have he := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (3 / 4 : ℝ)) 3
    norm_num [Finset.sum_range_succ] at he
    linarith
  simpa only [one_div] using (inv_anti₀ (by norm_num : 0 < (2 : ℝ)) h)

private theorem binomial_mgf_three_quarters (m : ℕ) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (∑ j ∈ Finset.range (m + 1), binomialCountMass m β j * Real.exp (-(j : ℝ) * (3 / 4))) ≤
      Real.exp (-(m * β) / 2) := by
  have hj (j : ℕ) : Real.exp (-(j : ℝ) * (3 / 4)) = (Real.exp (-(3 / 4 : ℝ)))^j := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  simp only [hj, binomial_mgf]
  have hbase : 1 - β + β * Real.exp (-(3 / 4 : ℝ)) ≤ Real.exp (-(β / 2)) := by
    have hs := mul_le_mul_of_nonneg_left exp_neg_three_quarters_le_half hβ.1
    linarith [Real.add_one_le_exp (-(β / 2))]
  calc
    _ ≤ (Real.exp (-(β / 2))) ^ m := pow_le_pow_left₀
      (add_nonneg (sub_nonneg.mpr hβ.2) (mul_nonneg hβ.1 (Real.exp_nonneg _))) hbase _
    _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring

theorem binomialLowerTail_le_exp_eighth (m : ℕ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    binomialLowerTail m β ≤ Real.exp (-(m * β) / 8) := by
  unfold binomialLowerTail
  calc
    _ ≤ ∑ j ∈ Finset.range (m + 1), Real.exp (3 * (m * β) / 8) *
        (binomialCountMass m β j * Real.exp (-(j : ℝ) * (3 / 4))) := by
      apply Finset.sum_le_sum
      intro j _
      have hm := binomialCountMass_nonneg m j hβ
      split
      · rename_i hj
        have he : 1 ≤ Real.exp (3 * (m * β) / 8 + -(j : ℝ) * (3 / 4)) :=
          Real.one_le_exp_iff.mpr (by linarith)
        calc
          _ = binomialCountMass m β j * 1 := by rw [mul_one]
          _ ≤ binomialCountMass m β j * Real.exp (3 * (m * β) / 8 + -(j : ℝ) * (3 / 4)) :=
            mul_le_mul_of_nonneg_left he hm
          _ = _ := by rw [Real.exp_add]; ring
      · positivity
    _ ≤ Real.exp (3 * (m * β) / 8) * Real.exp (-(m * β) / 2) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (binomial_mgf_three_quarters m hβ) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem binomialNegativeMoment_half_mean {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (m h : ℕ) (hm : 0 < (m : ℝ) * β) :
    binomialNegativeMoment m β h ≤
      (2 / (m * β))^h + Real.exp (-(m * β) / 8) := by
  let c := 2 / ((m : ℝ) * β)
  have hc₀ : 0 ≤ c := by unfold c; positivity
  have hc : (m * β / 2)⁻¹ = c := by simp [c]
  unfold binomialNegativeMoment
  calc
    _ ≤ ∑ j ∈ Finset.range (m + 1),
      ((if (j : ℝ) < m * β / 2 then binomialCountMass m β j else 0) +
        binomialCountMass m β j * c^h) := by
      apply Finset.sum_le_sum
      intro j _
      have hp := binomialCountMass_nonneg m j hβ
      by_cases hj : (j : ℝ) < m * β / 2
      · rw [ite_eq_left hj]
        exact (div_le_self hp (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg j)))).trans
          (le_add_of_nonneg_right (mul_nonneg hp (pow_nonneg hc₀ _)))
      · rw [ite_eq_right hj, zero_add, div_eq_mul_inv, ← inv_pow]
        apply mul_le_mul_of_nonneg_left _ hp
        apply pow_le_pow_left₀ (by positivity)
        rw [← hc]
        exact inv_anti₀ (div_pos hm (by norm_num)) (by linarith [le_of_not_gt hj])
    _ = binomialLowerTail m β + c^h := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, binomialCountMass_sum, one_mul, binomialLowerTail]
    _ ≤ _ := by
      rw [add_comm]
      exact add_le_add_right (binomialLowerTail_le_exp_eighth m hβ) _

theorem binomialNegativeMoment_one_seventh {m : ℕ} (hm : 0 < m) (h : ℕ) :
    binomialNegativeMoment m (1 / 7) h ≤
      ((2 : ℝ) ^ (m / 56 : ℕ))⁻¹ + (14 / (m : ℝ))^h := by
  have h₀ : 0 < (m : ℝ) := by exact_mod_cast hm
  have hb := binomialNegativeMoment_half_mean (β := 1 / 7) (by norm_num) m h
    (mul_pos h₀ (by norm_num))
  have hdiv : ((m / 56 : ℕ) : ℝ) ≤ m / 56 := by
    refine (le_div_iff₀ (by norm_num : 0 < (56 : ℝ))).2 ?_
    exact_mod_cast Nat.div_mul_le_self m 56
  have hE : Real.exp (-(m : ℝ) / 56) ≤ ((2 : ℝ) ^ (m / 56 : ℕ))⁻¹ := by
    calc
      _ ≤ Real.exp (-((m / 56 : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 1 ^ (m / 56 : ℕ))⁻¹ := by rw [Real.exp_neg, ← Real.exp_natCast_mul, mul_one]
      _ ≤ _ := inv_anti₀ (by positivity)
        (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  rw [show 2 / ((m : ℝ) * (1 / 7)) = 14 / (m : ℝ) by ring,
    show -((m : ℝ) * (1 / 7)) / 8 = -(m : ℝ) / 56 by ring] at hb
  exact hb.trans (by linarith)

end Paper.ScalarRisk
