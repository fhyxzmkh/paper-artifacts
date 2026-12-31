import V8Math.PairEnergy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {t q : ℝ}

theorem capPhi_pair_bound (ht : 0 < t) (he : t ≤ 0.01) :
    capPhi (signalC t 1) 2 ≤ 1+capPert t := by
  rw [capPhi_pair,pairOffset_sq]
  exact (mul_le_mul_of_nonneg_left (pairWeight_bound ht he) (Real.exp_pos _).le).trans
    (pairPolynomial_bound ht he)

theorem capD_signal_pair (ht : 0 < t) (he : t ≤ 0.01) :
    capD (signalC t 1) 2 ≤ √(capPert t) :=
  Real.sqrt_le_sqrt (by linarith only [capPhi_pair_bound ht he])

theorem capD_signal (ht : 0 < t) (he : t ≤ 0.01) (hq : 2 ≤ q) :
    capD (signalC t 1) q ≤ √(capPert t) :=
  capD_envelope hq (signalC_lp t 1) (signalC_mean (by rw [abs_of_pos ht]; linarith) _)
    (capD_signal_pair ht he) (fun _ hk => capD_signal_gap ht he hk)

theorem capPhi_signal (ht : 0 < t) (he : t ≤ 0.01) (hq : 2 ≤ q) :
    capPhi (signalC t 1) q ≤ 1+capPert t := by
  have h := capPhi_of_capD (capD_signal ht he hq)
  rwa [Real.sq_sqrt (capPert_nonneg t)] at h

theorem standardG_neg_preserve :
    MeasurePreserving (MeasurableEquiv.neg ℝ) standardG standardG :=
  ⟨measurable_neg,by change standardG.map (fun x : ℝ => -x) = standardG
                     simp [standardG,gaussianReal_map_neg]⟩

theorem complexG_neg_preserve :
    MeasurePreserving (MeasurableEquiv.neg ℂ) complexG complexG := by
  have h := standardG_neg_preserve.prod standardG_neg_preserve
  refine ⟨measurable_neg,?_⟩
  have e : (MeasurableEquiv.neg ℂ) ∘ complexStd =
      complexStd ∘ Prod.map (MeasurableEquiv.neg ℝ) (MeasurableEquiv.neg ℝ) := by
    funext x
    change -complexStd x = complexStd (-x.1,-x.2)
    simp only [complexStd,Complex.ofReal_neg]
    ring
  rw [complexG,Measure.map_map (MeasurableEquiv.neg ℂ).measurable complexStd_meas,
    e,← Measure.map_map complexStd_meas h.measurable,h.map_eq]

theorem signalC_reflect (t : ℝ) (ζ : ℂ) (x : ℝ) : signalC (-t) ζ (-x) = signalC t ζ x := by
  simp only [signalC,signalExcess,signalLikelihood_neg,neg_neg]

theorem signalC_transform_neg (t : ℝ) (ζ z : ℂ) :
    scalarTransform (signalC (-t) ζ) (-z) = scalarTransform (signalC t ζ) z := by
  rw [scalarTransform,← standardG_neg_preserve.integral_comp']
  change (∫ x, signalC (-t) ζ (-x)*complexShift (-z) (-x) ∂standardG) = _
  simp only [scalarTransform,signalC_reflect,complexShift,Complex.ofReal_neg,neg_mul_neg,neg_sq]

theorem capPhi_signal_neg (t q : ℝ) (ζ : ℂ) :
    capPhi (signalC (-t) ζ) q = capPhi (signalC t ζ) q := by
  rw [capPhi,← complexG_neg_preserve.integral_comp',capPhi]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change ‖1+scalarTransform (signalC (-t) ζ) (-z/(√q:ℂ))‖^(2*q) = _
  rw [neg_div,signalC_transform_neg]

end
end V8.RealModel
