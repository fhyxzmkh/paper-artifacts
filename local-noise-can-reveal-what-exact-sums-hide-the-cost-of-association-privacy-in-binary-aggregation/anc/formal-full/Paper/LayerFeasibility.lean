import Paper.LayerMoments
import Paper.SymmetricConstruction

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {T h : ℕ}

/-- Testing one Walsh moment per order suffices for a layer law. The grouped
coefficient gives a linear equation in the T+1 layer densities. -/
theorem layerMask_moments_iff_system (f : Fin (T + 1) → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hm : ∑ k, (T.choose k.val : ℝ) * f k = (2 : ℝ)^T) (μ : ℝ) :
    (∀ I : Finset (Fin T), I.card ≤ h → (layerMask f hf hm).moment I = μ^I.card) ↔
      ∀ j : ℕ, j ≤ h →
        (∑ k : Fin (T + 1), (T.choose k.val : ℝ) *
          (f k * (layerPolynomial T k.val).coeff j)) =
          (2 : ℝ)^T * (T.choose j : ℝ) * μ^j := by
  classical
  constructor
  · intro hM j hj
    have hsum :
        ∑ I ∈ (Finset.univ : Finset (Fin T)).powersetCard j, (layerMask f hf hm).moment I =
          (T.choose j : ℝ) * μ^j := by
      calc
        _ = ∑ I ∈ (Finset.univ : Finset (Fin T)).powersetCard j, μ^j := by
          apply Finset.sum_congr rfl
          intro I hI
          have he := (Finset.mem_powersetCard.mp hI).2
          rw [hM I (he ▸ hj), he]
        _ = _ := by simp [Finset.card_powersetCard, nsmul_eq_mul]
    have h := layerMask_sumMoments f hf hm j
    rw [hsum] at h
    calc
      _ = ((T.choose j : ℝ) * μ^j) * (2 : ℝ)^T := ((eq_div_iff (by positivity)).mp h).symm
      _ = _ := by ring
  · intro hS I hI
    let q := layerMask f hf hm
    have hq : q.PermutationInvariant := layerMask_permutationInvariant f hf hm
    have hcI : I.card ≤ T := by simpa using Finset.card_le_univ I
    have hc : (T.choose I.card : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hcI).ne'
    have hsum :
        ∑ J ∈ (Finset.univ : Finset (Fin T)).powersetCard I.card, q.moment J =
          (T.choose I.card : ℝ) * q.moment I := by
      calc
        _ = ∑ J ∈ (Finset.univ : Finset (Fin T)).powersetCard I.card, q.moment I := by
          apply Finset.sum_congr rfl
          intro J hJ
          exact q.moment_eq_of_card_eq hq (Finset.mem_powersetCard.mp hJ).2
        _ = _ := by simp [Finset.card_powersetCard, nsmul_eq_mul]
    have h := layerMask_sumMoments f hf hm I.card
    change (∑ J ∈ (Finset.univ : Finset (Fin T)).powersetCard I.card, q.moment J) = _ at h
    rw [hsum, hS I.card hI] at h
    apply mul_left_cancel₀ hc
    calc
      _ = ((2 : ℝ)^T * (T.choose I.card : ℝ) * μ^I.card) / (2 : ℝ)^T := h
      _ = _ := by field_simp

theorem exists_layer_uniform_system (hT : 0 < T) (hh : 0 < h) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ f : Fin (T + 1) → ℝ, (∀ k, 1 - α ≤ f k ∧ f k ≤ 1 + α) ∧
      ∀ j : ℕ, j ≤ h →
        (∑ k : Fin (T + 1), (T.choose k.val : ℝ) *
          (f k * (layerPolynomial T k.val).coeff j)) =
          (2 : ℝ)^T * (T.choose j : ℝ) * (extensionGain T h α)^j := by
  obtain ⟨f, hf, hm, hb, hM⟩ := exists_layer_uniform_mask hT hh hα₀ hα₁
  exact ⟨f, hb, (layerMask_moments_iff_system f hf hm _).1 hM⟩

end Paper
