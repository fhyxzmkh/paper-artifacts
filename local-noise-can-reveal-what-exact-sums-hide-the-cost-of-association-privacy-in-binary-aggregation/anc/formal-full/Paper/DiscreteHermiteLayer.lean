import Paper.LayerFeasibility

set_option autoImplicit false

namespace Paper

open scoped BigOperators

noncomputable def discreteHermiteLayer (T j : ℕ) (k : Fin (T+1)) : ℝ :=
  (Real.sqrt T)^j / (T.choose j : ℝ) * (layerPolynomial T k.val).coeff j

noncomputable def weightedDiscreteHermite (T j : ℕ) (w : Fin (T+1) → ℝ) : ℝ :=
  (∑ k, (T.choose k.val : ℝ) * (w k*discreteHermiteLayer T j k)) /
    (∑ k, (T.choose k.val : ℝ) * w k)

/-- Exact realization of the finite Hermite moment vector as an exchangeable
mask with the corresponding distinct-coordinate moments. -/
theorem exists_layer_mask_of_weightedDiscreteHermite {T h : ℕ} (hT : 0 < T) (hhT : h ≤ T)
    {ε m : ℝ} (w : Fin (T+1) → ℝ) (hw : ∀ k, w k ∈ Set.Icc (1 : ℝ) (Real.exp ε))
    (hmom : ∀ j : ℕ, 0 < j → j ≤ h → weightedDiscreteHermite T j w = m^j) :
    ∃ q : MaskLaw T, q.PermutationInvariant ∧ PureLDP q.channel ε ∧
      ∀ I : Finset (Fin T), I.card ≤ h → q.moment I = (m/Real.sqrt T)^I.card := by
  classical
  let S := ∑ k : Fin (T+1), (T.choose k.val : ℝ)*w k
  let D := (2 : ℝ)^T
  let L := Real.sqrt (T : ℝ)
  have hS : 0 < S := by
    unfold S
    refine Finset.sum_pos' (fun k _ => mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hw k).1)) ?_
    refine ⟨(0 : Fin (T+1)),Finset.mem_univ _,?_⟩
    simp only [Fin.val_zero,Nat.choose_zero_right,Nat.cast_one,one_mul]
    exact zero_lt_one.trans_le (hw 0).1
  have hD : 0 < D := by unfold D; positivity
  have hT₀ : 0 < (T : ℝ) := by exact_mod_cast hT
  have hL : 0 < L := Real.sqrt_pos.mpr hT₀
  let f (k : Fin (T+1)) := D/S*w k
  have hf (k : Fin (T+1)) : 0 ≤ f k :=
    mul_nonneg (div_nonneg hD.le hS.le) (zero_le_one.trans (hw k).1)
  have hf₁ : (∑ k, (T.choose k.val : ℝ)*f k) = D := by
    have he (k : Fin (T+1)) : (T.choose k.val : ℝ)*f k = (D/S)*((T.choose k.val : ℝ)*w k) := by
      unfold f
      ring
    simp only [he,← Finset.mul_sum]
    exact div_mul_cancel₀ D hS.ne'
  let q := layerMask f hf hf₁
  refine ⟨q,layerMask_permutationInvariant f hf hf₁,?_, ?_⟩
  · apply layerMask_pureLDP_of_bounds f hf hf₁ (D/S) (Real.exp ε*(D/S)) ε
    · intro k
      exact le_mul_of_one_le_right (div_nonneg hD.le hS.le) (hw k).1
    · intro k
      rw [mul_comm (Real.exp ε)]
      exact mul_le_mul_of_nonneg_left (hw k).2 (div_nonneg hD.le hS.le)
    · rfl
  · have horder (r : ℕ) (hr : r ≤ h) :
        (∑ k, (T.choose k.val : ℝ)*(f k*(layerPolynomial T k.val).coeff r)) =
          D*(T.choose r : ℝ)*(m/L)^r := by
      by_cases hz : r = 0
      · subst r
        have hcz (k : Fin (T+1)) : (layerPolynomial T k.val).coeff 0 = 1 := by
          unfold layerPolynomial
          simp [Polynomial.coeff_zero_eq_eval_zero]
        simpa only [hcz,mul_one,Nat.choose_zero_right,Nat.cast_one,pow_zero] using hf₁
      · have hrT := hr.trans hhT
        have hch : 0 < (T.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrT
        have hlr := pow_pos hL r
        have he := (div_eq_iff hS.ne').mp (hmom r (Nat.pos_of_ne_zero hz) hr)
        change (∑ k : Fin (T+1), (T.choose k.val : ℝ)*(w k*discreteHermiteLayer T r k)) =
          m^r*S at he
        have he' : (L^r/(T.choose r : ℝ)) *
            (∑ k : Fin (T+1), (T.choose k.val : ℝ)*(w k*(layerPolynomial T k.val).coeff r)) =
          m^r*S := by
          rw [← he,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          unfold discreteHermiteLayer L
          ring
        apply (mul_left_cancel₀ (div_pos hlr hch).ne')
        have hf' :
            (∑ k : Fin (T+1), (T.choose k.val : ℝ)*(f k*(layerPolynomial T k.val).coeff r)) =
            (D/S)*(∑ k : Fin (T+1), (T.choose k.val : ℝ)*(w k*(layerPolynomial T k.val).coeff r)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          unfold f
          ring
        rw [hf',← mul_left_comm,he',div_pow]
        field_simp
    exact (layerMask_moments_iff_system (h := h) f hf hf₁ (m/L)).2 horder


end Paper

