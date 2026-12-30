import Paper.RowMoments

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

theorem badCoordinates_card_le (e : Fin T → ℝ) (he : ∀ t, 0 ≤ e t)
    (L : ℝ) (hL : ∑ t, e t ≤ L) (τ : ℝ) :
    (((Finset.univ.filter fun t => τ < e t).card : ℕ) : ℝ) * τ ≤ L := by
  classical
  let bad : Finset (Fin T) := Finset.univ.filter fun t => τ < e t
  have h₁ : (∑ _ ∈ bad, τ) ≤ ∑ t ∈ bad, e t :=
    Finset.sum_le_sum fun t ht => (Finset.mem_filter.mp ht).2.le
  have h₂ : (∑ t ∈ bad, e t) ≤ ∑ t, e t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t _ _ => he t)
  simpa only [Finset.sum_const, nsmul_eq_mul] using h₁.trans (h₂.trans hL)

theorem exists_coordinate_with_gain_bound (e μ : Fin T → ℝ) (he : ∀ t, 0 ≤ e t)
    (hμ : ∀ t, 0 ≤ μ t) (L τ : ℝ) (hL : ∑ t, e t ≤ L) (hτ : 0 < τ)
    (hT : L / τ < (T : ℝ)) :
    ∃ t, e t ≤ τ ∧ μ t ≤ (∑ s, μ s) / ((T : ℝ) - L / τ) := by
  classical
  let good : Finset (Fin T) := Finset.univ.filter fun t => e t ≤ τ
  let bad : Finset (Fin T) := Finset.univ.filter fun t => τ < e t
  have hbad : (bad.card : ℝ) ≤ L / τ :=
    (le_div_iff₀ hτ).2 (badCoordinates_card_le e he L hL τ)
  have hsum : good.card + bad.card = T := by
    simpa only [good, bad, not_le, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun t => e t ≤ τ)
  have hsumR : (good.card : ℝ) + (bad.card : ℝ) = (T : ℝ) := by exact_mod_cast hsum
  have hgood : (T : ℝ) - L / τ ≤ good.card := by linarith
  have hden : 0 < (T : ℝ) - L / τ := sub_pos.2 hT
  have hgp : 0 < (good.card : ℝ) := hden.trans_le hgood
  have hg : good.Nonempty := Finset.card_pos.1 (by exact_mod_cast hgp)
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image good μ hg
  have hm : (good.card : ℝ) * μ t ≤ ∑ s ∈ good, μ s := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := good) (fun s hs => hmin s hs))
  have hsumμ : (∑ s ∈ good, μ s) ≤ ∑ s, μ s :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun s _ _ => hμ s)
  refine ⟨t, (Finset.mem_filter.mp ht).2, (le_div_iff₀ hden).2 ?_⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hgood (hμ t)).trans (hm.trans hsumμ)

end Paper