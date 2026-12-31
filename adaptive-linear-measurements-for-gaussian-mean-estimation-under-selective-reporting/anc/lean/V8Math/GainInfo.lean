import V8Math.GainSwitch

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem gainPair_meas : Measurable gainPair :=
  (rawSignScore_meas.comp measurable_fst).add (rawSignScore_meas.comp measurable_snd)

theorem gainFull_meas : Measurable gainFull :=
  (gainPair_meas.comp groupLeft_preserving.measurable).add
    (rawSignScore_meas.comp groupRight_preserving.measurable)

theorem gainH_plane_lp : FourthLp (Function.uncurry gainH) planeG := by
  rw [show Function.uncurry gainH = fun p => gainPair (planeRotate halfNoise halfNoise p)
    from funext fun p => (gainH_rotate p).symm]
  exact gainPair_four.comp (planeRotate_preserving halfNoise_rotation)

theorem gainH_plane_two : (∫ p, gainH p.1 p.2^2 ∂planeG) = 2*signVariance := by
  rw [← gainPair_two,preserved_integral (planeRotate_preserving halfNoise_rotation)
    (gainPair_meas.pow_const (2:ℕ))]
  simp_rw [gainH_rotate]

theorem gainDelta_int : Integrable (fun x => max (signVariance-splitGain x) 0) standardG := by
  have hs : Measurable splitGain := by
    have h := oddGaussianTail_meas
    unfold splitGain
    fun_prop
  have hm : Measurable (fun x => max (signVariance-splitGain x) 0) := by fun_prop
  refine (integrable_const (μ := standardG) (1:ℝ)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact max_le (by unfold signVariance;linarith [sq_nonneg capBiasUnit,splitGain_nonneg x]) zero_le_one

theorem gainT_second : (∫ p, gainT p^2 ∂groupG) = gainInfo := by
  have hi : Integrable (fun p : Group3 => gainSwitch p.1 p.2 ^ 2) groupG :=
    gainSwitch_four.second.integrable_sq
  have hj : Integrable (fun p : ℝ × ℝ => gainH p.1 p.2 ^ 2) planeG :=
    gainH_plane_lp.second.integrable_sq
  rw [preserved_integral turnPair_preserving (gainT_meas.pow_const (2:ℕ))]
  simp_rw [gainT_rotate]
  rw [integral_prod _ hi]
  simp_rw [gainSwitch_second]
  rw [integral_add hj.integral_prod_left gainDelta_int,← integral_prod _ hj,
    gainH_plane_two,gainDelta_identity,gainInfo]

theorem gainInfo_bounds : 0.76210 < gainInfo ∧ gainInfo < 0.763 := by
  obtain ⟨hl,hu,hb,_⟩ := biasUnit_bounds
  have ht := pow_le_pow_left₀ (by norm_num) hb 3
  unfold gainInfo signVariance
  constructor
  · unfold gainDelta;linarith
  · linarith [gainDelta_bounds.2]

end
end V8.RealModel
