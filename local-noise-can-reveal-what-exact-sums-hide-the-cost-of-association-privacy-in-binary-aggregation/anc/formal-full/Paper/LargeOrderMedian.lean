import Paper.MedianMoment
import Paper.LowerMomentOrder
import Paper.AverageMask

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

theorem averagedMask_evenMoment_le (Q : Channel T) {ε : ℝ} (hQ : PureLDP Q ε) (r : ℕ) :
    ∑ u, (averagedMask Q).weight u * (normalizedSignSum u)^(2*r) ≤
      Real.exp ε * fairSignMoment T (2*r) := by
  have hN : (0 : ℝ) < Fintype.card (Row T) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Row T))
  have hle (u : Row T) : (averagedMask Q).weight u ≤ Real.exp ε / (Fintype.card (Row T) : ℝ) := by
    apply (le_div_iff₀ hN).2
    have h := (averagedMask_density_bounds Q ε hQ u).2
    simpa only [MaskLaw.density, mul_comm] using h
  calc
    _ ≤ ∑ u : Row T, (Real.exp ε / (Fintype.card (Row T) : ℝ)) * (normalizedSignSum u)^(2*r) :=
      Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_right (hle u) (by
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg _) _))
    _ = _ := by rw [← Finset.mul_sum, fairSignMoment, uniformMean, div_mul_eq_mul_div, mul_div_assoc]

theorem largeOrder_exists_median {ε δ : ℝ} (Q : Channel T) (μ : Fin T → ℝ)
    (hQ : PureLDP Q ε) (hcal : Calibrated Q μ)
    (hμ : ∀ i, 0 ≤ μ i ∧ μ i ≤ 1) (hn : 2 ≤ n) (hT : 8 ≤ T)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hJ : 256 ≤ momentOrder n T δ)
    (hgap : |(∑ u, (averagedMask Q).weight u * (normalizedSignSum u)^(lowerMomentOrder n T δ)) -
      (∑ u, (productMask μ hμ).weight u * (normalizedSignSum u)^(lowerMomentOrder n T δ))| ≤ 1) :
    ∃ v : ℝ, 0 ≤ v ∧
      AtLeastHalf (Finset.univ.filter fun t => μ t ≤ v) ∧
      v^2 * (T : ℝ) * momentOrder n T δ ≤ 8192 * Real.exp ε := by
  have hT₀ : 0 < T := by omega
  let _ : Nonempty (Fin T) := ⟨⟨0,hT₀⟩⟩
  obtain ⟨v,hv,_,hh,hl⟩ := exists_gain_median μ (fun t => (hcal t).1.le)
  obtain ⟨he,h4,horder,_,hhalf⟩ := lowerMomentOrder_bounds hn hT₀ hδ₀ hδ₁ hJ
  obtain ⟨r,hr⟩ := he
  have horderEq : lowerMomentOrder n T δ = 2*r := by omega
  rw [horderEq] at h4 horder hhalf hgap
  have hm := fairSignMoment_even_ge_one hT₀ r
  have ha := averagedMask_evenMoment_le Q hQ r
  have hp :
      ∑ y, (productMask μ hμ).weight y * (normalizedSignSum y)^(2*r) ≤
          (Real.exp ε + 1) * fairSignMoment T (2*r) := by
    have habs := neg_le_of_abs_le hgap
    linarith only [hm,ha,habs]
  have hg := medianGain_square_mul_le_of_moment hT (by omega : 1 ≤ r)
    (by omega : 4*r ≤ T) hv hμ hh hp
  push_cast at horder
  have hl' : momentOrder n T δ ≤ 256 * (r : ℝ) := by linarith
  refine ⟨v,hv,hl,?_⟩
  have := mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ v^2 * (T : ℝ))
  linarith only [this,hg]

end Paper
