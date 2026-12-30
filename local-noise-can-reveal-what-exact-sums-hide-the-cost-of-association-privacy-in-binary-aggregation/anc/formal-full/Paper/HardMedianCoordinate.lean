import Paper.HardCoordinateLemma
import Paper.GainMedian

set_option autoImplicit false

namespace Paper

theorem exists_hardCoordinate_below_median (ε B : ℝ) :
    ∃ N : ℕ, 16 ≤ N ∧
      ∀ T : ℕ, N ≤ T → ∀ (Q : Channel T) (μ : Fin T → ℝ) (γ v : ℝ),
      PureLDP Q ε → Regular Q γ B → AtLeastHalf (Finset.univ.filter fun t => μ t ≤ v) →
      ∃ t, μ t ≤ v ∧ hardCoordinateEnergy Q t ≤ (Real.sqrt T)⁻¹ := by
  let L : ℝ := (2 + Real.exp ε) * B^2
  have hL : 0 ≤ L := by unfold L; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt ((4*(L+1))^2)
  refine ⟨max 16 M, le_max_left _ _, ?_⟩
  intro T hT Q μ γ v hpriv hreg hv
  let S := (Finset.univ : Finset (Fin T)).filter
    (fun t => (Real.sqrt T)⁻¹ < hardCoordinateEnergy Q t)
  have hT16 : 16 ≤ T := (le_max_left 16 M).trans hT
  have hTR : (16 : ℝ) ≤ T := by exact_mod_cast hT16
  have hTR₀ : 0 < (T : ℝ) := by linarith
  have hs : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hTR₀
  have hsL : 4*(L+1) < Real.sqrt (T : ℝ) := by
    apply (sq_lt_sq₀ (by positivity) hs.le).mp
    rw [Real.sq_sqrt hTR₀.le]
    exact hM.trans_le (by exact_mod_cast (le_max_right 16 M).trans hT)
  have hsum : ∑ t, hardCoordinateEnergy Q t ≤ L :=
    (hardCoordinateEnergy_sum_le Q ε hpriv).trans
      (mul_le_mul_of_nonneg_left (reportEnergy_of_regular Q hreg) (by positivity))
  have hcard : (S.card : ℝ) * (Real.sqrt T)⁻¹ ≤ L := by
    calc
      _ = ∑ t ∈ S, (Real.sqrt T)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ S, hardCoordinateEnergy Q t :=
        Finset.sum_le_sum (fun t ht => (Finset.mem_filter.mp ht).2.le)
      _ ≤ ∑ t, hardCoordinateEnergy Q t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t _ _ =>
          hardCoordinateEnergy_nonneg Q t)
      _ ≤ L := hsum
  have hcard' : (S.card : ℝ) ≤ L * Real.sqrt T := by
    rw [← div_eq_mul_inv] at hcard
    exact (div_le_iff₀ hs).mp hcard
  have hsize : (S.card : ℝ) < (T : ℝ) / 4 := by
    have H := mul_lt_mul_of_pos_right (show 4*L < Real.sqrt (T : ℝ) by linarith) hs
    rw [← pow_two, Real.sq_sqrt hTR₀.le] at H
    linarith
  have hf : (T : ℝ) ≤ 2 * ((T / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show T ≤ 2 * (T/2) + 1 by omega)
  have hSf : S.card < T / 2 := by
    exact_mod_cast (show (S.card : ℝ) < ((T / 2 : ℕ) : ℝ) by linarith)
  obtain ⟨t,ht,hg⟩ := exists_below_median_outside μ hv S hSf
  refine ⟨t,hg,?_⟩
  exact le_of_not_gt (fun h => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

end Paper
