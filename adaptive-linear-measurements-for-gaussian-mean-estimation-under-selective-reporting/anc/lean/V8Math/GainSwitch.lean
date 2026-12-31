import V8Math.GainPairVariance

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def gainT (p : Group3) :=
  if signVariance < splitGain (groupU p) then rawSignScore p.1+rawSignScore p.2.1
  else gainMean (groupU p)+rawSignScore p.2.2

def gainSwitch (v : ℝ) (p : ℝ × ℝ) :=
  if signVariance < splitGain v then gainH v p.1 else gainMean v+rawSignScore p.2

theorem gainT_rotate (p : Group3) : gainT (turnPair p) = gainSwitch p.1 p.2 := by
  rw [gainT,groupU_turnPair]
  rfl

theorem gainFull_rotate (p : Group3) :
    gainFull (turnPair p) = gainH p.1 p.2.1 + rawSignScore p.2.2 := rfl

theorem gainH_rotate (p : ℝ × ℝ) :
    gainPair (planeRotate halfNoise halfNoise p) = gainH p.1 p.2 := by
  simp only [gainPair,planeRotate,gainH,halfNoise_eq_div]
  congr 2 <;> ring

theorem gainT_meas : Measurable gainT := by
  have hu : Measurable groupU := by unfold groupU;fun_prop
  have hm : Measurable gainMean := by
    have h := oddGaussianTail_meas
    unfold gainMean
    fun_prop
  exact Measurable.ite (hu gainChoice_meas) ((rawSignScore_meas.comp measurable_fst).add
    (rawSignScore_meas.comp measurable_snd.fst)) ((hm.comp hu).add (rawSignScore_meas.comp measurable_snd.snd))

theorem gainMean_four : FourthLp gainMean standardG := by
  have hh : FourthLp oddGaussianTail standardG :=
    FourthLp.of_bound ⟨1,zero_le_one,oddGaussianTail_bound⟩ oddGaussianTail_meas
  simpa only [neg_mul,← sub_eq_add_neg,gainMean] using!
    (std_fourLp.scale (√2*capBiasUnit)).add (hh.scale (-2))

theorem gainT_four : FourthLp gainT groupG := by
  have hu : MeasurePreserving groupU groupG standardG :=
    (measurePreserving_fst (ν := planeG)).comp turnPair_preserving
  have hs := hu.measurable gainChoice_meas
  apply FourthLp.ite (p := fun p => signVariance < splitGain (groupU p)) hs
  · exact gainPair_four.comp groupLeft_preserving
  · exact (gainMean_four.comp hu).add (raw_score_fourLp.comp groupRight_preserving)

theorem gainSwitch_four : FourthLp (Function.uncurry gainSwitch) groupG := by
  rw [show Function.uncurry gainSwitch = fun p => gainT (turnPair p)
    from funext fun p => (gainT_rotate p).symm]
  exact gainT_four.comp turnPair_preserving

theorem gainSwitch_slice (v : ℝ) : FourthLp (gainSwitch v) planeG := by
  unfold gainSwitch
  by_cases h : signVariance < splitGain v
  · simp only [ite_eq_left h]
    exact (gainH_four v).comp measurePreserving_fst
  · simp only [ite_eq_right h]
    exact (FourthLp.const (gainMean v)).add (raw_score_fourLp.comp measurePreserving_snd)

theorem gainSwitch_second (v : ℝ) :
    (∫ p, gainSwitch v p^2 ∂planeG) =
      (∫ x, gainH v x^2 ∂standardG) + max (signVariance-splitGain v) 0 := by
  unfold gainSwitch
  by_cases hv : signVariance < splitGain v
  · simp only [ite_eq_left hv]
    rw [integral_fun_fst (fun x => gainH v x^2),probReal_univ,one_smul,
      max_eq_right (sub_nonpos.mpr hv.le),add_zero]
  · simp only [ite_eq_right hv]
    rw [independent_square (memLp_const (μ := standardG) (gainMean v)) rawSignScore_lp
      rawSignScore_mean,integral_const,probReal_univ,one_smul,gainH_second,raw_score_second,
      max_eq_left (sub_nonneg.mpr (le_of_not_gt hv))]
    ring

end
end V8.RealModel
