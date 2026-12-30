import Paper.FeedbackSmoothing
import Paper.PositiveDensitySmoothing
import Paper.ProductFairAux

set_option autoImplicit false

namespace Paper

variable {T m h : ℕ}

theorem Dfb_nonneg (q : MaskLaw T) (n : ℕ) : 0 ≤ Dfb q n := by
  have hm : 0 ∈ samePrefixTV q n := by
    let rule : FeedbackRule n T := fun _ _ _ => false
    exact ⟨rule, rule, fun _ _ _ _ => rfl, ((TV_eq_zero_iff _ _).2 rfl).symm⟩
  exact le_csSup (samePrefixTV_bddAbove _ _) hm

/-- The fixed fair fraction of the product can be certified directly from its marginal gains. -/
theorem productMask_has_fairAux_of_gain_upper (μ : Fin T → ℝ)
    (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hβ' : β < 1) (hb : ∀ t, μ t ≤ 1 - β) :
    Nonempty (FairAuxOf (productMask μ hμ) β) := by
  choose r hr hrm hrec using fun t => productBit_fair_mixture (μ t) β hβ'
    (by simpa [abs_of_nonneg (hμ t).1] using hb t)
  apply product_bit_mixture_has_fairAux _ β hβ r hr hrm
  intro u
  change (∏ t, if u t = true then truthProb (μ t) else 1 - truthProb (μ t)) =
    ∏ t, (β / 2 + (1 - β) * r t (u t))
  exact Finset.prod_congr rfl fun t _ => hrec t (u t)

/-- The squared feedback bound for an arbitrary verified negative binomial moment estimate. -/
theorem productMask_feedback_squared_of_energy {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) (q : MaskLaw T) (μ : Fin T → ℝ)
    (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1)
    (hμfair : ∀ t, μ t ≤ 1 - β)
    (hbox : ∀ u, β ≤ q.density u)
    (hmom : ∀ I : Finset (Fin T), I.card ≤ h → q.moment I = ∏ t ∈ I, μ t)
    (C : ℝ) (hC : uniformMean (fun u => (q.density u - (productMask μ hμ).density u)^2) ≤ C)
    (a : ℝ) (ht : ScalarRisk.binomialNegativeMoment m β (h + 1) ≤ a) :
    (Dfb q (m + 1))^2 ≤ (((m + 1 : ℕ) : ℝ)^2) * C * a := by
  let p := productMask μ hμ
  let E := smoothingEnergy (m + 1) β q p
  have hI : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ.le, hβ'.le⟩
  have hC₀ : 0 ≤ C := le_trans (by unfold uniformMean; positivity) hC
  have haux₁ := fairAux_of_density_lower q hI.1 hβ' hbox
  have haux₂ := productMask_has_fairAux_of_gain_upper μ hμ hI hβ' hμfair
  have hqpos (u : Row T) : 0 < q.weight u :=
    pos_of_mul_pos_right (hβ.trans_le (hbox u))
      (Nat.cast_nonneg _)
  have hp₀ : ∀ t, μ t < 1 := fun t => (hμfair t).trans_lt (sub_lt_self _ hβ)
  have hD := Dfb_le_two_comparisons (n := m + 1) q p hqpos (productMask_Dfb_eq_zero μ hμ hp₀)
    (fun rule => feedback_smoothing_with_fairAux q p β haux₁ haux₂ rule)
  have hD₀ : 0 ≤ Dfb q (m + 1) := Dfb_nonneg q _
  have hD' : Dfb q (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * Real.sqrt E :=
    hD.trans_eq (by ring)
  have hv : 0 ≤ ScalarRisk.binomialNegativeMoment m β (h + 1) :=
    ScalarRisk.binomialNegativeMoment_nonneg _ _ hI
  have he : E ≤ C * a := by
    have h := smoothingEnergy_le_tail (n := m + 1) q p hI (fun I hI =>
      productMask_walshGap_low q μ hμ hmom I hI)
    simp only [Nat.add_sub_cancel] at h
    have hnorm : ∑ I, (walshGap q p I)^2 ≤ C := by
      rw [show (∑ I, (walshGap q p I)^2) =
        uniformMean (fun u => (q.density u - p.density u)^2) from walsh_parseval _]
      exact hC
    exact h.trans ((mul_le_mul_of_nonneg_right hnorm hv).trans
      (mul_le_mul_of_nonneg_left ht hC₀))
  have hE : 0 ≤ E := Finset.sum_nonneg fun I _ =>
    mul_nonneg (sq_nonneg _) (ScalarRisk.binomialNegativeMoment_nonneg _ _ hI)
  calc
    _ ≤ ((((m + 1 : ℕ) : ℝ) * Real.sqrt E)^2) := pow_le_pow_left₀ hD₀ hD' _
    _ = ((((m + 1 : ℕ) : ℝ)^2) * E) := by rw [mul_pow, Real.sq_sqrt hE]
    _ ≤ _ := (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (by
      ring)

end Paper
