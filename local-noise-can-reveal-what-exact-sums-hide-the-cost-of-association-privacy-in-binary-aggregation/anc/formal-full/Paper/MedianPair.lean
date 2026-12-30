import Paper.PairWeighted
import Paper.GainMedian

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

private theorem powersetCard_two_cast {α : Type*} (S : Finset α) :
    2 * (S.card.choose 2 : ℝ) = (S.card : ℝ) * (S.card - 1) := by
  classical
  have h := pairProductSum_double S (fun _ => (1 : ℝ))
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard,
    one_pow] at h
  rw [h]
  ring

theorem maskPairGain_lower_of_median {μ : Fin T → ℝ} {v : ℝ} (hT : 8 ≤ T)
    (hμ : ∀ i, 0 ≤ μ i) (hv : 0 ≤ v)
    (hh : AtLeastHalf (Finset.univ.filter fun i => v ≤ μ i)) :
    v^2 / 16 * (T.choose 2 : ℝ) ≤ maskPairGain μ := by
  classical
  let H := (Finset.univ : Finset (Fin T)).filter (fun i => v ≤ μ i)
  let P := H.powersetCard 2
  have hH : T / 2 ≤ H.card := hh
  have hTR : (8 : ℝ) ≤ T := by exact_mod_cast hT
  have hn : (T : ℝ) ≤ 2 * (H.card : ℝ) + 1 := by
    exact_mod_cast (show T ≤ 2 * H.card + 1 by omega)
  have hp : (T : ℝ) / 4 ≤ H.card := by linarith
  have hp' : (T : ℝ) / 4 ≤ (H.card : ℝ) - 1 := by linarith
  have hmul := mul_le_mul hp hp' (by positivity : 0 ≤ (T : ℝ)/4) (Nat.cast_nonneg _)
  have hh' := powersetCard_two_cast H
  have ht' := powersetCard_two_cast (Finset.univ : Finset (Fin T))
  simp only [Finset.card_univ, Fintype.card_fin] at ht'
  have hcnt : (T.choose 2 : ℝ) / 16 ≤ P.card := by
    change _ ≤ ((H.powersetCard 2).card : ℝ)
    rw [Finset.card_powersetCard]
    nlinarith only [hmul, hh', ht', hTR]
  calc
    _ = v^2 * ((T.choose 2 : ℝ)/16) := by ring
    _ ≤ v^2 * P.card := mul_le_mul_of_nonneg_left hcnt (sq_nonneg _)
    _ ≤ ∑ I ∈ P, ∏ t ∈ I, μ t := by
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro I hI
      have hm := Finset.mem_powersetCard.mp hI
      have h := Finset.prod_le_prod₀ (s := I) (f := fun _ => v) (g := μ)
        (fun _ _ => hv) (fun t ht => (Finset.mem_filter.mp (hm.1 ht)).2)
      simpa only [Finset.prod_const, hm.2] using h
    _ ≤ maskPairGain μ := by
      unfold maskPairGain
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.powersetCard_mono (Finset.subset_univ H))
        (fun I _ _ => Finset.prod_nonneg fun t _ => hμ t)

end Paper
