import Paper.GaussianMaskRealization
import Paper.GaussianMomentTarget
import Paper.ArbitraryUpper
import Paper.FeedbackProduct
import Paper.MaskFeedbackEnergy
import Paper.Boundaries

set_option autoImplicit false

namespace Paper

open Filter Asymptotics
open scoped Topology

private theorem feedback_power_isLittleO {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (k : ℕ) :
    (fun j => (n j : ℝ)^((1 - (k : ℝ))/2)) =o[atTop]
      (fun j => (n j : ℝ)^(1 - (k : ℝ)/2)) := by
  have hpos : ∀ᶠ j in atTop, 0 < (n j : ℝ) := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
    exact_mod_cast hj
  apply (isLittleO_iff_tendsto' ?_).mpr
  · have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp
      (tendsto_natCast_atTop_atTop.comp hn)
    refine (tendsto_inv_atTop_zero.comp ht).congr' ?_
    filter_upwards [hpos] with j hj
    change ((n j : ℝ)^((1 : ℝ)/2))⁻¹ =
      (n j : ℝ)^((1-(k : ℝ))/2)/(n j : ℝ)^(1-(k : ℝ)/2)
    rw [← Real.rpow_neg hj.le, ← Real.rpow_sub hj]
    congr 1
    ring
  · filter_upwards [hpos] with j hj
    exact fun h => False.elim ((Real.rpow_pos_of_pos hj _).ne' h)

theorem gaussianCapacity_mask_sequence_with_moments {n T : ℕ → ℕ} {ε γ B : ℝ}
    (hε : 0 < ε) (hγ : γ ≤ 1) (hB : 1 ≤ B) {k : ℕ} (hk : 0 < k)
    (hTpos : ∀ j, 0 < T j) (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop) :
    ∃ (q : ∀ j, MaskLaw (T j)) (m : ℕ → ℝ),
      Tendsto m atTop (𝓝 (gaussianMomentValue ε k)) ∧
      (∀ j, Calibrated (q j).channel (fun _ => m j/Real.sqrt (T j))) ∧
      (∀ (mode : DecoderMode) j, mode.admissible (q j).channel ε γ B) ∧
      StaticOrderTarget k n (fun j => D (q j).channel (n j)) ∧
      FeedbackOrderTarget k n (fun j => Dfb (q j) (n j)) ∧
      (∀ j (I : Finset (Fin (T j))), I.card ≤ k →
        (q j).moment I = (m j/Real.sqrt (T j))^I.card) := by
  obtain ⟨a,ha,hAvail⟩ := gaussianMomentCapacity_achievable_masks hk hε
  let good (j : ℕ) := ∃ q : MaskLaw (T j), PureLDP q.channel ε ∧
    Calibrated q.channel (fun _ => a (T j)/Real.sqrt (T j)) ∧
    ∀ I : Finset (Fin (T j)), I.card ≤ k → q.moment I = (a (T j)/Real.sqrt (T j))^I.card
  have hGood : ∀ᶠ j in atTop, good j := by
    filter_upwards [hT.eventually hAvail] with j hj
    obtain ⟨q,_,hp,hc,hm,_⟩ := hj
    exact ⟨q,hp,hc,hm⟩
  have hq (j : ℕ) : ∃ (q : MaskLaw (T j)) (v : ℝ), PureLDP q.channel ε ∧
      Calibrated q.channel (fun _ => v/Real.sqrt (T j)) ∧
      (∀ I : Finset (Fin (T j)), I.card ≤ k →
        q.moment I = (v/Real.sqrt (T j))^I.card) ∧ (good j → v = a (T j)) := by
    by_cases hj : good j
    · obtain ⟨q,hp,hc,hm⟩ := hj
      exact ⟨q,a (T j),hp,hc,hm,fun _ => rfl⟩
    · have hs : 0 < Real.sqrt (T j : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hTpos j)
      refine ⟨equalGainMask hε (hTpos j), equalGain ε (T j)*Real.sqrt (T j),
        (equalGainMask_exact_private hε (hTpos j) (n := n j)).1,?_,?_,fun h => (hj h).elim⟩
      · simpa only [mul_div_cancel_right₀ _ hs.ne'] using equalGainMask_calibrated hε (hTpos j)
      · intro I _
        rw [mul_div_cancel_right₀ _ hs.ne',equalGainMask,productMask_moment,Finset.prod_const]
  choose q m hp hc hMom hTied using hq
  have hApprox : Tendsto m atTop (𝓝 (gaussianMomentValue ε k)) := by
    rw [gaussianMomentValue_eq_capacity hε.le]
    exact (ha.comp hT).congr' (hGood.mono fun j hj => (hTied j hj).symm)
  have hMode (mode : DecoderMode) (j : ℕ) : mode.admissible (q j).channel ε γ B := by
    refine ⟨hp j,⟨_,hc j⟩,?_⟩
    cases mode
    · exact (q j).channel_regular hγ hB
    · trivial
  obtain ⟨C,_,hBound⟩ := calibrated_mask_fixed_feedback_order hε k
  have hE : ∀ᶠ j in atTop, Dfb (q j) (n j) ≤ C * (n j : ℝ)^((1-(k : ℝ))/2) := by
    filter_upwards [hn.eventually (eventually_ge_atTop 2)] with j hnj
    apply hBound (n j) (T j) hnj _ _ (hp j) (hc j)
    intro I hI
    rw [hMom j I hI]
    simp only [Finset.prod_const]
  have hFb : (fun j => Dfb (q j) (n j)) =O[atTop]
      (fun j => (n j : ℝ)^((1-(k : ℝ))/2)) := by
    apply IsBigO.of_bound C
    filter_upwards [hE] with j hj
    rw [Real.norm_of_nonneg (Dfb_nonneg _ _),Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact hj
  have hD : (fun j => D (q j).channel (n j)) =O[atTop]
      (fun j => (n j : ℝ)^((1-(k : ℝ))/2)) := by
    apply IsBigO.of_bound C
    filter_upwards [hE] with j hj
    rw [Real.norm_of_nonneg (D_mem_unitInterval _ _).1,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact (D_le_Dfb (q j) (n j)).trans hj
  refine ⟨q,m,hApprox,hc,hMode,?_,fun _ => hFb,hMom⟩
  by_cases hk₁ : k = 1
  · exact Or.inl hk₁
  · exact Or.inr ⟨by omega,hD.trans_isLittleO (feedback_power_isLittleO hn k)⟩

theorem gaussianCapacity_mask_sequence {n T : ℕ → ℕ} {ε γ B : ℝ}
    (hε : 0 < ε) (hγ : γ ≤ 1) (hB : 1 ≤ B) {k : ℕ} (hk : 0 < k)
    (hTpos : ∀ j, 0 < T j) (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop) :
    ∃ (q : ∀ j, MaskLaw (T j)) (m : ℕ → ℝ),
      Tendsto m atTop (𝓝 (gaussianMomentValue ε k)) ∧
      (∀ j, Calibrated (q j).channel (fun _ => m j/Real.sqrt (T j))) ∧
      (∀ (mode : DecoderMode) j, mode.admissible (q j).channel ε γ B) ∧
      StaticOrderTarget k n (fun j => D (q j).channel (n j)) ∧
      FeedbackOrderTarget k n (fun j => Dfb (q j) (n j)) := by
  obtain ⟨q,m,hm,hcal,hQ,hD,hF,_⟩ := gaussianCapacity_mask_sequence_with_moments
    hε hγ hB hk hTpos hn hT
  exact ⟨q,m,hm,hcal,hQ,hD,hF⟩

end Paper
