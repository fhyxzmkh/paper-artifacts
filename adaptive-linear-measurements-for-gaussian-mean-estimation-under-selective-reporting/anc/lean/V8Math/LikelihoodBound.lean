import V8Math.LikelihoodLift

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {B : κ → Option ι → ℝ}
  {L : (κ → ℝ) → ℝ} {t : ℝ}

theorem capPhi_signal_abs (t q : ℝ) (ζ : ℂ) :
    capPhi (signalC t ζ) q = capPhi (signalC |t| ζ) q := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht,capPhi_signal_neg]

theorem likelihoodLift_bound (ho : OrthoRows B)
    (hl : ∀ i, leverage B (some i) ≤ 1/2) (ht : 0 < |t|) (he : |t| ≤ 0.01) :
    (∫ z, ‖likelihoodLift ho t 1 z‖^2 ∂gaussianRows κ) ≤
      (1+capPert |t|)^reportTrace B := by
  refine cap_BL_uniform ho hl (signalC_lp t 1) (signalC_mean (by linarith) 1)
    (by have h := capPert_nonneg |t|;positivity) ?_
  intro q hq
  rw [capPhi_signal_abs]
  exact capPhi_signal ht he hq

theorem likelihoodLift_circle (ho : OrthoRows B)
    (hl : ∀ i, leverage B (some i) ≤ 1/2) (hr : reportTrace B ≤ 19)
    (ht : 0 < |t|) (he : |t| ≤ 0.01) {ζ : ℂ} (hz : ‖ζ‖ = 0.35/|t|) :
    ‖likelihoodLift ho t ζ‖^2 ≤ (1+0.138^2:ℝ)^19 := by
  have hh : (∫ z, ‖likelihoodLift ho t ζ z‖^2 ∂gaussianRows κ) ≤
      (1+0.138^2:ℝ)^reportTrace B := by
    refine cap_BL_uniform ho hl (signalC_lp t ζ) (signalC_mean (by linarith) ζ)
      (by norm_num) ?_
    intro q hq
    rw [capPhi_signal_abs]
    exact capPhi_circle ht he hz hq
  rw [complexLp_energy] at hh
  have hr' : reportTrace B ≤ ((19:ℕ):ℝ) := by norm_num;exact hr
  exact hh.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hr').trans_eq
    (Real.rpow_natCast _ _))

theorem likelihood_bound (ho : OrthoRows B)
    (hl : ∀ i, leverage B (some i) ≤ 1/2) (ht : 0 < |t|) (he : |t| ≤ 0.01)
    (hd : ProjectedDensity (projectRows B) (signInput ι t) (gaussianRows κ) L)
    (hi : MemLp L 2 (gaussianRows κ))
    (hc : ConditionalView (projectRows B) (signInput ι 0) (inputLikelihood t) L) :
    (∫ z, (L z-1)^2 ∂gaussianRows κ) ≤ (1+capPert |t|)^reportTrace B-1 := by
  rw [likelihood_centered hi (projected_likelihood_mass (by linarith) hd),
    ← likelihoodLift_one_energy ho hi hc]
  exact sub_le_sub (likelihoodLift_bound ho hl ht he) le_rfl

theorem cap_likelihood_both (ho : OrthoRows B) (hl : ∀ i, leverage B (some i) ≤ 1/2)
    (ht : 0 < t) (he : t ≤ 0.01) :
    ∃ L₁ L₂ : (κ → ℝ) → ℝ,
      ProjectedDensity (projectRows B) (signInput ι t) (gaussianRows κ) L₁ ∧
      ProjectedDensity (projectRows B) (signInput ι (-t)) (gaussianRows κ) L₂ ∧
      MemLp L₁ 2 (gaussianRows κ) ∧ MemLp L₂ 2 (gaussianRows κ) ∧
      (∫ z, (L₁ z-1)^2 ∂gaussianRows κ) ≤ (1+capPert t)^reportTrace B-1 ∧
      (∫ z, (L₂ z-1)^2 ∂gaussianRows κ) ≤ (1+capPert t)^reportTrace B-1 := by
  have hp : |t| ≤ 1 := by rw [abs_of_pos ht];linarith
  have hn : |-t| ≤ 1 := by rw [abs_neg];exact hp
  obtain ⟨L₁,d₁,i₁,c₁⟩ := likelihood_exists ho hp
  obtain ⟨L₂,d₂,i₂,c₂⟩ := likelihood_exists ho hn
  refine ⟨L₁,L₂,d₁,d₂,i₁,i₂,?_ ,?_⟩
  · simpa only [abs_of_pos ht] using
      likelihood_bound ho hl (abs_pos.mpr ht.ne') (by rw [abs_of_pos ht];exact he) d₁ i₁ c₁
  · simpa only [abs_neg,abs_of_pos ht] using
      likelihood_bound (t := -t) ho hl (by rw [abs_neg,abs_of_pos ht];exact ht)
        (by rw [abs_neg,abs_of_pos ht];exact he) d₂ i₂ c₂

end
end V8.RealModel
