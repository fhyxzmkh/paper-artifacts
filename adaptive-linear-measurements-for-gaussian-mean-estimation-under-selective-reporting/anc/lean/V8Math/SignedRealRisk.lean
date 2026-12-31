import V8Math.SignedIdealRisk
import V8Math.SignedPenalty
import V8Math.SignedPilotNumeric

open Real Set MeasureTheory ProbabilityTheory
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace V8.RealModel
noncomputable section

theorem signed_centered_adaptive_risk {n k : ℕ} (hn : 0 < n) (hk : 2000 ≤ k)
    {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h) (he : ε ∈ Ioc (0:ℝ) 0.015)
    (hns : 194 ≤ (n:ℝ)*ε^2) :
    let lam := (k:ℝ)*ε^2
    let y := min (0.8*lam) 1
    (∫ z, signedCenteredIdeal (n := n) (k := k) signedContrast4 signedTotal2 2 0.497 y z^2
      ∂signedInputLaw n k ε h) ≤ capSquare ε*(signedAdaptiveFactor lam-0.000001) := by
  intro lam y
  have he' : ε ∈ Ioc (0:ℝ) 1 := ⟨he.1,he.2.trans (by norm_num)⟩
  have hε := he.1
  have hkr : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hlam : 0 < lam := by unfold lam; positivity
  have hdom := signed_y_domain hlam
  have hp : (0.497:ℝ) ∈ Icc 0 (3/4) := by constructor <;> norm_num
  have hpilot := signed_pilot_factor_two hn hk he hdom.1
  have hpilot' : 1.66/((n:ℝ)*ε^2) ≤ 0.008599 :=
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hns).trans (by norm_num)
  have hb {g : ℝ → ℝ} (hg : BandShape g) (hβ : 0 ≤ shapeBias g) :
      (∫ z, signedCenteredIdeal (n := n) (k := k) signedContrast4 signedTotal2 2 0.497 y z^2
        ∂signedInputLaw n k ε g) ≤ capSquare ε*(signedAdaptiveFactor lam-0.000001) := by
    have hM := signed_two_moments_bounds hg he hβ
    obtain ⟨A0,A1,V,W,W2⟩ := hM
    have hβ' : shapeBias g ∈ Icc (0:ℝ) 1 := ⟨hβ,(abs_le.mp hg.bias_bound).2⟩
    have hR := signed_centered_ideal_risk hn (show 0 < k by omega) hg he' signedContrast4 signedTotal2
      hp hdom.1.1 W W2
    have hTrade := signed_two_risk_tradeoff hβ' hdom.1 hdom.2 A0 A1 V
    refine hR.trans (mul_le_mul_of_nonneg_left ?_ (by unfold capSquare; positivity))
    have hP := hpilot.trans hpilot'
    refine (add_le_add hTrade hP).trans ?_
    exact le_of_eq (by unfold signedAdaptiveFactor; change _ = (1-0.1929*y)^2+0.195*y^2/lam+0.0086-0.000001; ring)
  by_cases hβ : 0 ≤ shapeBias h
  · exact hb hh hβ
  · have hβ' : 0 ≤ shapeBias (reflectShape h) := by
      rw [shapeBias_reflect]
      exact neg_nonneg.mpr (le_of_not_ge hβ)
    have hr := hb hh.reflect hβ'
    rw [← (signed_inputs_reflect hh ⟨he.1.le,he'.2⟩ n k).integral_comp'] at hr
    simpa only [MeasurableEquiv.neg_apply,signed_centered_ideal_neg,neg_sq] using hr

theorem signed_centered_fixed_risk {n k : ℕ} (hn : 0 < n) {ε : ℝ} {h : ℝ → ℝ}
    (hh : BandShape h) (he : ε ∈ Ioc (0:ℝ) 0.015)
    (hns : 175 ≤ (n:ℝ)*ε^2) (hks : 6 ≤ (k:ℝ)*ε^2) :
    (∫ z, signedCenteredIdeal (n := n) (k := k) signedFixedContrast4 signedTotal4 4 0.25 1.25 z^2
      ∂signedInputLaw n k ε h) ≤ capSquare ε*0.84 := by
  have he' : ε ∈ Ioc (0:ℝ) 1 := ⟨he.1,he.2.trans (by norm_num)⟩
  have hε := he.1
  have hε2 : ε^2 ≤ (0.015:ℝ)^2 := pow_le_pow_left₀ he.1.le he.2 _
  have hkr : (2000:ℝ) ≤ k := by
    by_contra! h
    have hc := mul_le_mul h.le hε2 (sq_nonneg ε) (by norm_num)
    linarith only [hc,hks]
  have hk : 2000 ≤ k := by exact_mod_cast hkr
  have hp : (0.25:ℝ) ∈ Icc 0 (3/4) := by constructor <;> norm_num
  have hpilot := signed_pilot_factor_four hn hk he
  have hpilot' : 1.70/((n:ℝ)*ε^2) ≤ 1.70/175 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hns
  have hQ : (1.25:ℝ)^2/((k:ℝ)*ε^2) ∈ Icc (0:ℝ) (1.25^2/6) := by
    have hkR : (0:ℝ) < k := by linarith only [hkr]
    exact ⟨by positivity,div_le_div_of_nonneg_left (by norm_num) (by norm_num) hks⟩
  have hb {g : ℝ → ℝ} (hg : BandShape g) (hβ : 0 ≤ shapeBias g) :
      (∫ z, signedCenteredIdeal (n := n) (k := k) signedFixedContrast4 signedTotal4 4 0.25 1.25 z^2
        ∂signedInputLaw n k ε g) ≤ capSquare ε*0.84 := by
    obtain ⟨A0,A1,V,W,W2⟩ := signed_four_moments_bounds hg he hβ
    have hβ' : shapeBias g ∈ Icc (0:ℝ) 1 := ⟨hβ,(abs_le.mp hg.bias_bound).2⟩
    have hR := signed_centered_ideal_risk hn (show 0 < k by omega) hg he' signedFixedContrast4 signedTotal4
      hp (by norm_num : 0 ≤ (1.25:ℝ)) W W2
    have hTrade := signed_four_risk_tradeoff hβ' hQ A0 A1 V
    refine hR.trans (mul_le_mul_of_nonneg_left ?_ (by unfold capSquare; positivity))
    have hP := hpilot.trans hpilot'
    linarith only [hTrade,hP,hQ.2]
  by_cases hβ : 0 ≤ shapeBias h
  · exact hb hh hβ
  · have hβ' : 0 ≤ shapeBias (reflectShape h) := by
      rw [shapeBias_reflect]
      exact neg_nonneg.mpr (le_of_not_ge hβ)
    have hr := hb hh.reflect hβ'
    rw [← (signed_inputs_reflect hh ⟨he.1.le,he'.2⟩ n k).integral_comp'] at hr
    simpa only [MeasurableEquiv.neg_apply,signed_centered_ideal_neg,neg_sq] using hr

theorem signed_adaptive_raw_risk {n k : ℕ} (hn : 0 < n) (hk : 2000 ≤ k)
    {ε μ : ℝ} (he : ε ∈ Ioc (0:ℝ) 0.015) (hns : 194 ≤ (n:ℝ)*ε^2)
    (hμ : μ ∈ Icc (-1:ℝ) 1) {P : Measure ℝ} (hP : InBand μ ε P) :
    let lam := (k:ℝ)*ε^2
    let y := min (0.8*lam) 1
    (∫ z, (planOutput (signedAdaptivePlan n k y) z-μ)^2 ∂planLaw (SignedSite n k) noSeed P) ≤
       capSquare ε*signedAdaptiveFactor lam := by
  intro lam y
  let _ := hP.1
  have he' : ε ∈ Icc (0:ℝ) 1 := ⟨he.1.le,he.2.trans (by norm_num)⟩
  obtain ⟨h,hh,hm⟩ := hP.center_shape he.1 he'.2
  let _ := hh.prob he'
  have hc := (signed_inputs_preserving hm n k).comp (measurePreserving_snd (μ := noSeed.law))
  let R := fun z : SignedInputs n k => signedCenteredIdeal signedContrast4 signedTotal2 2 0.497 y z^2
  let H := signedAbortPenalty (n := n) (k := k)
  let idata := fun z : noSeed.space × (SignedSite n k → ℝ) => signedInputs μ z.2
  have hc' : MeasurePreserving idata (planLaw (SignedSite n k) noSeed P) (signedInputLaw n k ε h) := hc
  have hcap : (∫ z, R z+H z ∂signedInputLaw n k ε h) ≤ capSquare ε*signedAdaptiveFactor lam := by
    have hR := signed_centered_adaptive_risk hn hk hh he hns
    have hH := signed_abort_penalty_bound hn hk hh he hns
    rw [integral_add (signed_centered_ideal_sq_integrable hh he' _ _ (d := (2:ℝ)) (p := (0.497:ℝ))
      (by constructor <;> norm_num) y) (signed_abort_penalty_integrable hh he')]
    exact (add_le_add hR hH).trans (le_of_eq (by ring))
  have mRH : Measurable (fun z : SignedInputs n k => R z+H z) :=
    ((signed_centered_ideal_meas n k _ _ _ _ _).pow_const _).add (signed_abort_penalty_meas n k)
  refine le_trans ?_ hcap
  rw [preserved_integral hc' mRH]
  have hiRH : Integrable (fun z : SignedInputs n k => R z+H z) (signedInputLaw n k ε h) :=
    (signed_centered_ideal_sq_integrable hh he' signedContrast4 signedTotal2 (d := (2:ℝ)) (p := (0.497:ℝ))
      (by constructor <;> norm_num) y).add (signed_abort_penalty_integrable hh he')
  have hiPull : Integrable (fun z => R (idata z)+H (idata z)) (planLaw (SignedSite n k) noSeed P) :=
    hc'.integrable_comp_of_integrable hiRH
  refine integral_mono (planLoss_integrable noSeed (signedAdaptivePlan n k y) hμ P) hiPull ?_
  intro z
  change (planOutput (signedAdaptivePlan n k y) z-μ)^2 ≤ R (idata z)+H (idata z)
  have hsum := signed_absolute_two_rows.2.2
  have hR : R (idata z) = (signedIdeal y z.2-μ)^2 := by
    unfold R idata
    rw [signed_centered_ideal_eq hn μ z.2 signedContrast4 signedTotal2 2 _ _ signedContrast4_sum hsum,
      signed_ideal_with_adaptive]
  have hH : H (idata z) =
      if signedWeightEnergy (signedGroupContrast z.2) < 213 then (signedSamplePilot z.2-μ)^2 else 0 := by
    unfold H idata signedAbortPenalty
    rw [signed_pilot_residual_eq hn]
    by_cases he : signedWeightEnergy (signedGroupContrast z.2) < 213
    · rw [ite_eq_left he,ite_eq_left ((signed_abort_eq μ z.2).mpr he)]
    · rw [ite_eq_right he,ite_eq_right (fun h => he ((signed_abort_eq μ z.2).mp h))]
  rw [hR,hH]
  exact signed_actual_loss_le hn hμ z

theorem signed_fixed_raw_risk {n k : ℕ} (hn : 0 < n) {ε μ : ℝ}
    (he : ε ∈ Ioc (0:ℝ) 0.015) (hns : 175 ≤ (n:ℝ)*ε^2) (hks : 6 ≤ (k:ℝ)*ε^2)
    (hμ : μ ∈ Icc (-1:ℝ) 1) {P : Measure ℝ} (hP : InBand μ ε P) :
    (∫ z, (planOutput (signedFixedPlan n k) z-μ)^2 ∂planLaw (SignedSite n k) noSeed P) ≤ capSquare ε*0.84 := by
  let _ := hP.1
  have he' : ε ∈ Icc (0:ℝ) 1 := ⟨he.1.le,he.2.trans (by norm_num)⟩
  obtain ⟨h,hh,hm⟩ := hP.center_shape he.1 he'.2
  let _ := hh.prob he'
  let R := fun z : SignedInputs n k => signedCenteredIdeal signedFixedContrast4 signedTotal4 4 0.25 1.25 z^2
  let idata := fun z : noSeed.space × (SignedSite n k → ℝ) => signedInputs μ z.2
  have hc : MeasurePreserving idata (planLaw (SignedSite n k) noSeed P) (signedInputLaw n k ε h) :=
    (signed_inputs_preserving hm n k).comp (measurePreserving_snd (μ := noSeed.law))
  have hR : (∫ z, R z ∂signedInputLaw n k ε h) ≤ capSquare ε*0.84 :=
    signed_centered_fixed_risk hn hh he hns hks
  have mR : Measurable R := (signed_centered_ideal_meas n k _ _ _ _ _).pow_const _
  refine le_trans ?_ hR
  rw [preserved_integral hc mR]
  refine integral_mono (planLoss_integrable noSeed (signedFixedPlan n k) hμ P)
    (hc.integrable_comp_of_integrable (signed_centered_ideal_sq_integrable hh he' _ _
      (by constructor <;> norm_num) 1.25)) ?_
  intro z
  change (planOutput (signedFixedPlan n k) z-μ)^2 ≤ R (idata z)
  rw [signed_fixed_output hn]
  obtain ⟨_,_,_,hD,hU,_,_⟩ := signed_fixed_row_data
  unfold R idata
  rw [signed_centered_ideal_eq hn μ z.2 signedFixedContrast4 signedTotal4 4 _ _ hD hU]
  exact clipLocation_sq hμ _

end
end V8.RealModel
