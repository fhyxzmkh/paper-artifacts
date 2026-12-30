import Paper.FiniteRiskThresholdGain

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace Paper

variable {T : ℕ}

/-- The Hamming-tail threshold maximizes the unnormalized score expectation over all
private masks when its mean falls between the two adjacent attainable scores. -/
theorem integerThreshold_score_le_of_private {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ)
    {q : MaskLaw T} (hq : PureLDP q.channel ε)
    (hLower : 2 * (k : ℝ) - 2 - T ≤ integerThresholdMeanScore T (Real.exp ε) k)
    (hUpper : integerThresholdMeanScore T (Real.exp ε) k ≤ 2 * (k : ℝ) - T) :
    (∑ y, q.weight y * cubeSignSum y) ≤ integerThresholdMeanScore T (Real.exp ε) k := by
  let R := Real.exp ε
  let M := integerThresholdMeanScore T R k
  have hR : 1 ≤ R := Real.one_le_exp_iff.2 hε
  let U := integerThresholdRaw T R k
  let Z := ∑ y : Row T, U (cubeSignSum y)
  let q₁ := integerThresholdMask T R hR k
  have hRawPos s : 0 < U s := by
    unfold U integerThresholdRaw
    split
    · exact zero_lt_one.trans_le hR
    · exact zero_lt_one
  have hZ : 0 < Z := Finset.sum_pos (fun _ _ => hRawPos _) Finset.univ_nonempty
  have hMean : (∑ y, q₁.weight y * cubeSignSum y) = M := by
    unfold M integerThresholdMeanScore integerThresholdLevelNumer
    exact integerThresholdMask_expect_score hR k (fun x => x)
  have hCenter : ∑ y : Row T, q₁.weight y * (cubeSignSum y - M) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hMean, q₁.mass, one_mul, sub_self]
  have hRel y : U (cubeSignSum y) = Z * q₁.weight y := by
    change _ = Z * (U (cubeSignSum y) / Z)
    field_simp
  have hZero : ∑ y : Row T, U (cubeSignSum y) * (cubeSignSum y - M) = 0 := by
    simp_rw [hRel, mul_assoc, ← Finset.mul_sum, hCenter, mul_zero]
  obtain ⟨p,_,hp⟩ := Finset.exists_min_image (Finset.univ : Finset (Row T)) q.weight Finset.univ_nonempty
  let a := q.weight p
  have haLo (y : Row T) : a ≤ q.weight y := hp y (Finset.mem_univ _)
  have haHi (y : Row T) : q.weight y ≤ R * a := (q.channel_pureLDP_iff ε).1 hq y p
  have hTerm (y : Row T) :
      q.weight y * (cubeSignSum y - M) ≤ a * U (cubeSignSum y) * (cubeSignSum y - M) := by
    unfold U integerThresholdRaw
    split
    · rename_i hy
      have hs : 0 ≤ cubeSignSum y - M := by dsimp only [M, R]; linarith only [hy,hUpper]
      rw [mul_comm a R]
      exact mul_le_mul_of_nonneg_right (haHi y) hs
    · rename_i hy
      rw [mul_one]
      have hs : cubeSignSum y - M ≤ 0 := by
        have hb : (ScalarRisk.bitCount y).val < k := by
          rw [cubeSignSum_eq_bitCount] at hy
          by_contra! hh
          have hk : (k : ℝ) ≤ (ScalarRisk.bitCount y).val := by exact_mod_cast hh
          linarith only [hy,hk]
        have hb' : ((ScalarRisk.bitCount y).val : ℝ) + 1 ≤ k := by
          exact_mod_cast (Nat.succ_le_of_lt hb)
        rw [cubeSignSum_eq_bitCount]
        dsimp only [M, R]
        linarith only [hb', hLower]
      exact mul_le_mul_of_nonpos_right (haLo y) hs
  have hOrder := Finset.sum_le_sum fun y (_ : y ∈ (Finset.univ : Finset (Row T))) => hTerm y
  simp_rw [mul_assoc a] at hOrder
  rw [← Finset.mul_sum, hZero, mul_zero] at hOrder
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, q.mass, one_mul] at hOrder
  exact sub_nonpos.mp hOrder

theorem threshold_gain_optimal_homogeneous {q : MaskLaw T} {g : ℝ} (t : Fin T) (k : ℕ)
    (hq : PureLDP q.channel 4) (hg : ∀ j, q.gain j = g)
    (hLower : 2 * (k : ℝ) - 2 - T ≤ integerThresholdMeanScore T (Real.exp 4) k)
    (hUpper : integerThresholdMeanScore T (Real.exp 4) k ≤ 2 * (k : ℝ) - T) :
    g ≤ (tableThresholdMask T 4 k).gain t := by
  have hT : 0 < (T : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt t.isLt
  have he : (∑ y, q.weight y * cubeSignSum y) = (T : ℝ) * g := by
    unfold cubeSignSum
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    change (∑ j, q.gain j) = _
    simp only [hg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h := integerThreshold_score_le_of_private (by norm_num) k hq hLower hUpper
  rw [he] at h
  rw [tableThresholdMask_gain]
  norm_num
  exact (le_div_iff₀ hT).2 (by simpa only [mul_comm g] using h)

theorem threshold_T64_budget4_optimal_homogeneous {q : MaskLaw 64} {g : ℝ} (t : Fin 64)
    (hq : PureLDP q.channel 4) (hg : ∀ j, q.gain j = g) :
    g ≤ (tableThresholdMask 64 4 39).gain t := by
  obtain ⟨h₀,h₁⟩ := table4_threshold_gain_bounds t
  rw [tableThresholdMask_gain] at h₀ h₁
  exact threshold_gain_optimal_homogeneous t 39 hq hg
    (by norm_num at h₀ ⊢; linarith only [h₀])
    (by norm_num at h₁ ⊢; linarith only [h₁])

end Paper

