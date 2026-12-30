import Paper.SharpHighTarget
import Paper.SharpParityTarget

set_option autoImplicit false

namespace Paper

open Filter Asymptotics
open scoped Topology

theorem sample_rpow_isBigO_of_le {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {a b : ℝ}
    (h : a ≤ b) : (fun j => (n j : ℝ)^a) =O[atTop] (fun j => (n j : ℝ)^b) := by
  apply IsBigO.of_bound 1
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
  have hN : (1 : ℝ) ≤ n j := by exact_mod_cast hj
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hN h

theorem sample_rpow_isLittleO_of_lt {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {a b : ℝ}
    (h : a < b) : (fun j => (n j : ℝ)^a) =o[atTop] (fun j => (n j : ℝ)^b) := by
  have hN : ∀ᶠ j in atTop, (0 : ℝ) < n j := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
    exact_mod_cast hj
  apply (isLittleO_iff_tendsto' ?_).mpr
  · have ht := (tendsto_rpow_atTop (sub_pos.mpr h)).comp (tendsto_natCast_atTop_atTop.comp hn)
    refine (tendsto_inv_atTop_zero.comp ht).congr' ?_
    filter_upwards [hN] with j hj
    change ((n j : ℝ)^(b-a))⁻¹ = (n j : ℝ)^a/(n j : ℝ)^b
    rw [← Real.rpow_neg hj.le,← Real.rpow_sub hj,neg_sub]
  · filter_upwards [hN] with j hj
    exact fun h => False.elim ((Real.rpow_pos_of_pos hj _).ne' h)

theorem sharpHigh_order_attains_with_moments {n T : ℕ → ℕ} {ε γ B : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hB : 1 ≤ B) {k : ℕ} (hk : 0 < k)
    (hTpos : ∀ j, 0 < T j) (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hr : Tendsto (aspectRatio n T) atTop (𝓝 0)) (mode : DecoderMode) :
    ∃ (q : ∀ j, MaskLaw (T j)) (m : ℕ → ℝ),
      (∀ j, mode.admissible (q j).channel ε γ B) ∧
      (∀ j (I : Finset (Fin (T j))), I.card ≤ k →
        (q j).moment I = (m j/Real.sqrt (T j))^I.card) ∧
      FeedbackOrderTarget k n (fun j => Dfb (q j) (n j)) ∧
      Tendsto (fun j => ((n j : ℝ)/T j)*mode.risk (n j) (q j).channel) atTop
        (𝓝 (1/(4*(gaussianMomentValue ε k)^2))) := by
  obtain ⟨q,m,hm,hcal,hQ,hD,hF,hMom⟩ :=
    gaussianCapacity_mask_sequence_with_moments hε hγ₁ hB hk hTpos hn hT
  refine ⟨q,m,hQ mode,hMom,hF,?_⟩
  exact highInformation_risk_limit_of_lower_bound mode q m (gaussianMomentValue_positive_attained hε hk).1
    hm hn hT hcal (sharpHigh_all_allowed_lower hε hγ hγ₁ hk hTpos hn hT hr mode
      (fun j => (q j).channel) (hQ mode) hD)

theorem highInformation_first_power_frontier {n T : ℕ → ℕ} {ε γ B a : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hB : 1 ≤ B) (ha : a ≤ 1/2)
    (hTpos : ∀ j, 0 < T j) (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hr : Tendsto (aspectRatio n T) atTop (𝓝 0)) (mode : DecoderMode) :
    let C : ℝ := 1/(4*(gaussianMomentValue ε 1)^2)
    (∀ Q : (j : ℕ) → Channel (T j), (∀ j, mode.admissible (Q j) ε γ B) →
      (C : EReal) ≤ liminf (fun j => ((((n j : ℝ)/T j)*mode.risk (n j) (Q j) : ℝ) : EReal)) atTop) ∧
    ∃ (q : ∀ j, MaskLaw (T j)) (m : ℕ → ℝ),
      (∀ j, mode.admissible (q j).channel ε γ B) ∧
      (∀ j (I : Finset (Fin (T j))), I.card ≤ 2 →
        (q j).moment I = (m j/Real.sqrt (T j))^I.card) ∧
      (fun j => Dfb (q j) (n j)) =O[atTop] (fun j => (n j : ℝ)^(-a)) ∧
      Tendsto (fun j => ((n j : ℝ)/T j)*mode.risk (n j) (q j).channel) atTop (𝓝 C) := by
  refine ⟨fun Q hQ => sharpHigh_all_allowed_lower hε hγ hγ₁ (by norm_num : 0 < 1)
    hTpos hn hT hr mode Q hQ (Or.inl rfl),?_⟩
  obtain ⟨q,m,hQ,hMom,hF,hLim⟩ := sharpHigh_order_attains_with_moments hε hγ hγ₁ hB
    (by norm_num : 0 < 2) hTpos hn hT hr mode
  have heq := (gaussianMomentValue_adjacent_orders hε (show Odd 1 from ⟨0,by norm_num⟩)).1
  refine ⟨q,m,hQ,hMom,?_,?_⟩
  · exact (hF (by norm_num)).trans (sample_rpow_isBigO_of_le hn (by norm_num; linarith))
  · simpa only [← heq] using hLim

theorem highInformation_second_power_frontier {n T : ℕ → ℕ} {ε γ B a : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hB : 1 ≤ B)
    (ha₀ : 1/2 < a) (ha₁ : a ≤ 3/2)
    (hTpos : ∀ j, 0 < T j) (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hr : Tendsto (aspectRatio n T) atTop (𝓝 0)) (mode : DecoderMode) :
    let C : ℝ := 1/(4*(gaussianMomentValue ε 3)^2)
    (∀ Q : (j : ℕ) → Channel (T j), (∀ j, mode.admissible (Q j) ε γ B) →
      ((fun j => D (Q j) (n j)) =O[atTop] (fun j => (n j : ℝ)^(-a))) →
      (C : EReal) ≤ liminf (fun j => ((((n j : ℝ)/T j)*mode.risk (n j) (Q j) : ℝ) : EReal)) atTop) ∧
    ∃ (q : ∀ j, MaskLaw (T j)) (m : ℕ → ℝ),
      (∀ j, mode.admissible (q j).channel ε γ B) ∧
      (∀ j (I : Finset (Fin (T j))), I.card ≤ 4 →
        (q j).moment I = (m j/Real.sqrt (T j))^I.card) ∧
      (fun j => Dfb (q j) (n j)) =O[atTop] (fun j => (n j : ℝ)^(-a)) ∧
      Tendsto (fun j => ((n j : ℝ)/T j)*mode.risk (n j) (q j).channel) atTop (𝓝 C) := by
  constructor
  · intro Q hQ hD
    refine sharpHigh_all_allowed_lower hε hγ hγ₁ (by norm_num : 0 < 3) hTpos hn hT hr mode Q hQ
      (Or.inr ⟨by norm_num, ?_⟩)
    exact hD.trans_isLittleO (sample_rpow_isLittleO_of_lt hn (by norm_num; linarith))
  · obtain ⟨q,m,hQ,hMom,hF,hLim⟩ := sharpHigh_order_attains_with_moments hε hγ hγ₁ hB
      (by norm_num : 0 < 4) hTpos hn hT hr mode
    have heq := (gaussianMomentValue_adjacent_orders hε (show Odd 3 from ⟨1,by norm_num⟩)).1
    refine ⟨q,m,hQ,hMom,?_,?_⟩
    · exact (hF (by norm_num)).trans (sample_rpow_isBigO_of_le hn (by norm_num; linarith))
    · simpa only [← heq] using hLim

theorem highInformation_frontier_relative_constant {ε : ℝ} (hε : 0 < ε) :
    (1/(4*(gaussianMomentValue ε 3)^2))/(1/(4*(gaussianMomentValue ε 1)^2)) =
      (gaussianMomentValue ε 1/gaussianMomentValue ε 3)^2 := by
  have h₁ := (gaussianMomentValue_positive_attained hε (by norm_num : 0 < 1)).1.ne'
  have h₃ := (gaussianMomentValue_positive_attained hε (by norm_num : 0 < 3)).1.ne'
  field_simp

end Paper
