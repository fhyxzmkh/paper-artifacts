import Paper.MedianPair

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

theorem fairSignMoment_even_growth {r : ℕ} (hr : 1 ≤ r) (hTr : 4*r ≤ T) :
    (r : ℝ) * fairSignMoment T (2*r) ≤
      fairSignMoment T (2*r+2) - fairSignMoment T (2*r) := by
  have hT : 0 < T := by omega
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hTr' : (4 : ℝ) * r ≤ T := by exact_mod_cast hTr
  have hdiv : (r : ℝ) / T ≤ 1/4 := (div_le_iff₀ hTR).2 (by linarith)
  have hstep := fairSignMoment_even_step hT (show r ≤ T by omega)
  let m := fairSignMoment T (2*r)
  have hm : 0 ≤ m := le_trans (by norm_num) (fairSignMoment_even_ge_one hT r)
  have hf : (r : ℝ) + 1 ≤ (1 - (r : ℝ)/T)*(2*(r : ℝ)+1) := by
    have h := mul_le_mul_of_nonneg_right
      (show (3 : ℝ)/4 ≤ 1 - (r : ℝ)/T by linarith) (by positivity : (0 : ℝ) ≤ 2*(r : ℝ)+1)
    linarith
  have hh := (mul_le_mul_of_nonneg_right hf hm).trans hstep
  dsimp [m] at hh
  linarith only [hh]

theorem medianGain_square_mul_le_of_moment {r : ℕ} {R v : ℝ} {μ : Fin T → ℝ}
    (hT : 8 ≤ T) (hr : 1 ≤ r) (hTr : 4*r ≤ T) (hv : 0 ≤ v)
    (hμ : ∀ i, 0 ≤ μ i ∧ μ i ≤ 1) (hmed : AtLeastHalf (Finset.univ.filter fun i => v ≤ μ i))
    (hmoment : ∑ y, (productMask μ hμ).weight y * (normalizedSignSum y)^(2*r) ≤
      (R+1) * fairSignMoment T (2*r)) :
    v^2 * (T : ℝ) * (r : ℝ) ≤ 32 * R := by
  let m := fairSignMoment T (2*r)
  have hm : 0 < m := lt_of_lt_of_le (by norm_num) (fairSignMoment_even_ge_one (by omega) r)
  have hg := maskPairGain_lower_of_median hT (fun i => (hμ i).1) hv hmed
  have hch : 0 < (T.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ T by omega)
  have hgain : v^2 / 16 ≤ maskPairGain μ / (T.choose 2 : ℝ) :=
    (le_div_iff₀ hch).2 hg
  have hdiff := fairSignMoment_even_growth hr hTr
  have hdiff₀ : 0 ≤ fairSignMoment T (2*r+2) - m := by
    exact (mul_nonneg (Nat.cast_nonneg _) hm.le).trans hdiff
  have hpart : v^2 / 16 * ((T : ℝ) / 2 * ((r : ℝ)*m)) ≤ maskPairContribution μ (2*r) := by
    rw [maskPairContribution_eq (by omega : 2 ≤ T)]
    exact mul_le_mul hgain (mul_le_mul_of_nonneg_left hdiff (by positivity))
      (by positivity) ((div_nonneg (sq_nonneg v) (by norm_num)).trans hgain)
  have hupper := (uniform_and_pair_le_productMoment μ hμ (2*r)).trans hmoment
  have hp : v^2 * (T : ℝ) * (r : ℝ) * m ≤ (32 * R) * m := by
    change m + maskPairContribution μ (2*r) ≤ (R+1)*m at hupper
    linarith only [hupper,hpart]
  exact le_of_mul_le_mul_right hp hm

end Paper
