import Paper.BinomialSmoothing

set_option autoImplicit false

namespace Paper.ScalarRisk

noncomputable def binomialLowerTail85 (m : ℕ) (β : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    if (j : ℝ) < 17 / 20 * m * β then binomialCountMass m β j else 0

private theorem exp_neg_15_le : Real.exp (-(3 / 20 : ℝ)) ≤ 689 / 800 := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  have he := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (3 / 20 : ℝ)) 3
  norm_num [Finset.sum_range_succ] at he
  linarith

private theorem binomial_mgf_neg15 (m : ℕ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (∑ j ∈ Finset.range (m + 1), binomialCountMass m β j * Real.exp (-(j : ℝ) * (3 / 20))) ≤
      Real.exp (-(111 / 800) * m * β) := by
  have hj (j : ℕ) : Real.exp (-(j : ℝ) * (3 / 20)) = (Real.exp (-(3 / 20 : ℝ)))^j := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  simp only [hj, binomial_mgf]
  have hb : 1 - β + β * Real.exp (-(3 / 20 : ℝ)) ≤ Real.exp (-(111 / 800) * β) := by
    have h := mul_le_mul_of_nonneg_left exp_neg_15_le hβ.1
    linarith [Real.add_one_le_exp (-(111 / 800) * β)]
  calc
    _ ≤ (Real.exp (-(111 / 800) * β)) ^ m :=
      pow_le_pow_left₀
        (add_nonneg (sub_nonneg.mpr hβ.2) (mul_nonneg hβ.1 (Real.exp_nonneg _))) hb _
    _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring

theorem binomialLowerTail85_exp (m : ℕ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    binomialLowerTail85 m β ≤ Real.exp (-(9 / 800) * m * β) := by
  unfold binomialLowerTail85
  calc
    _ ≤ ∑ j ∈ Finset.range (m + 1), Real.exp (51 / 400 * m * β) *
        (binomialCountMass m β j * Real.exp (-(j : ℝ) * (3 / 20))) := by
      apply Finset.sum_le_sum
      intro j _
      have hm := binomialCountMass_nonneg m j hβ
      split
      · rename_i hj
        have he : 1 ≤ Real.exp (51 / 400 * m * β + -(j : ℝ) * (3 / 20)) :=
          Real.one_le_exp_iff.mpr (by linarith)
        calc
          _ = binomialCountMass m β j * 1 := by rw [mul_one]
          _ ≤ binomialCountMass m β j * Real.exp (51 / 400 * m * β + -(j : ℝ) * (3 / 20)) :=
            mul_le_mul_of_nonneg_left he hm
          _ = _ := by rw [Real.exp_add]; ring
      · positivity
    _ ≤ Real.exp (51 / 400 * m * β) * Real.exp (-(111 / 800) * m * β) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (binomial_mgf_neg15 m hβ) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

private theorem two_le_exp_25_div_36 : 2 ≤ Real.exp (25 / 36 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (25 / 36 : ℝ)) 5
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem binomialNegativeMoment_85 (m h b : ℕ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hb : (b : ℝ) * (25 / 36) ≤ (9 / 800) * m * β) :
    binomialNegativeMoment m β h ≤ ((2 : ℝ)^b)⁻¹ + ((1 + 17 / 20 * m * β)⁻¹)^h := by
  let a := 17 / 20 * (m : ℝ) * β
  let c := (1 + a)⁻¹
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hβ.1
  have hc : 0 ≤ c := inv_nonneg.mpr (by linarith)
  have htail : binomialLowerTail85 m β ≤ ((2 : ℝ)^b)⁻¹ := by
    refine (binomialLowerTail85_exp m hβ).trans ?_
    calc
      _ ≤ Real.exp (-((b : ℝ) * (25 / 36))) := Real.exp_le_exp.mpr (by linarith)
      _ = ((Real.exp (25 / 36))^b)⁻¹ := by rw [Real.exp_neg, Real.exp_natCast_mul]
      _ ≤ _ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) two_le_exp_25_div_36 _)
  unfold binomialNegativeMoment
  calc
    _ ≤ ∑ j ∈ Finset.range (m + 1),
      ((if (j : ℝ) < a then binomialCountMass m β j else 0) + binomialCountMass m β j * c^h) := by
      apply Finset.sum_le_sum
      intro j _
      have hp := binomialCountMass_nonneg m j hβ
      by_cases hj : (j : ℝ) < a
      · rw [ite_eq_left hj]
        exact (div_le_self hp (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg j)))).trans
          (le_add_of_nonneg_right (mul_nonneg hp (pow_nonneg hc _)))
      · rw [ite_eq_right hj, zero_add, div_eq_mul_inv, ← inv_pow]
        apply mul_le_mul_of_nonneg_left _ hp
        apply pow_le_pow_left₀ (by positivity)
        exact inv_anti₀ (by linarith) (by linarith [le_of_not_gt hj])
    _ = binomialLowerTail85 m β + c^h := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, binomialCountMass_sum, one_mul, binomialLowerTail85]
    _ ≤ _ := add_le_add htail le_rfl

end Paper.ScalarRisk
