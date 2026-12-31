import V8Math.PairPathDiff

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def unitSegment : Measure ℝ := volume.restrict (Icc 0 1)

instance unitSegment_prob : IsProbabilityMeasure unitSegment where
  measure_univ := by simp [unitSegment,Real.volume_Icc]

theorem segment_integral (f : ℝ → ℝ) :
    (∫ t, f t ∂unitSegment) = ∫ t in (0:ℝ)..1, f t := by
  rw [unitSegment,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one]

theorem segment_mem : ∀ᵐ t ∂unitSegment, t ∈ Icc (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

theorem segment_ftc {f g : ℝ → ℝ} (a : ℝ) (hf : Continuous f) (hg : Integrable g unitSegment)
    (hd : ∀ x, x ≠ a → HasDerivAt f (g x) x) :
    (∫ x, g x ∂unitSegment) = f 1-f 0 := by
  rw [segment_integral]
  have hgi : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hg
  by_cases ha : a ∈ Ioo (0:ℝ) 1
  · have h0 : IntervalIntegrable g volume 0 a :=
      hgi.mono_set (by rw [uIcc_of_le ha.1.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc_right ha.2.le)
    have h1 : IntervalIntegrable g volume a 1 :=
      hgi.mono_set (by rw [uIcc_of_le ha.2.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc_left ha.1.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals h0 h1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.1.le hf.continuousOn
        (fun x hx => hd x hx.2.ne) h0,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.2.le hf.continuousOn
        (fun x hx => hd x hx.1.ne') h1]
    ring
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hf.continuousOn
      (fun x hx => hd x (fun he => ha (he ▸ hx))) hgi

def pairE (a ε x : ℝ) := ∫ t, slideTerm a ε t x ∂unitSegment

theorem pairE_meas (a ε : ℝ) : Measurable (pairE a ε) :=
  ((slideTerm_meas a ε).stronglyMeasurable.integral_prod_left' (μ := unitSegment)).measurable

theorem upperPair_expand (a ε x : ℝ) :
    upperPairWeight a ε x = 1+ε*pairA a x+ε^2*pairB a x+ε^3*pairE a ε x := by
  by_cases h : a*ε=0
  · rcases mul_eq_zero.mp h with h|h
    · subst a
      simp [upperPairWeight,tiltTranslate,shiftLikelihood,pairWeight,pairA,pairB,
        pairE,slideTerm,pairG,pairP]
      ring
    · subst ε
      simp [upperPairWeight,tiltTranslate,shiftLikelihood,pairWeight]
  · have hi : Integrable (fun t => slideTerm a ε t x) unitSegment :=
      slideTerm_integrable a ε x
    have hd (t : ℝ) (ht : t ≠ -x/(a*ε)) : slideArg a ε t x ≠ 0 := by
      intro hx
      unfold slideArg at hx
      exact ht ((eq_div_iff h).mpr (by linarith))
    have he := segment_ftc (f := fun t => pairPath a ε t x) (-x/(a*ε))
      (pairPath_cont a ε x) (hi.const_mul (ε^3)) (fun t ht => pairPath_deriv a ε t x (hd t ht))
    rw [integral_const_mul,pairPath_start,pairPath_end] at he
    unfold pairE
    linarith only [he]

end
end V8.RealModel
