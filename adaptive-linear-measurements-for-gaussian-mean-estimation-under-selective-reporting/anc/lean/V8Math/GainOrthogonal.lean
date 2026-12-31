import V8Math.GainProjection
import V8Math.GroupCross
import V8Math.GroupParity

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem gainSwitch_first (v : ℝ) : (∫ p, gainSwitch v p ∂planeG) = gainMean v := by
  unfold gainSwitch
  by_cases hv : signVariance < splitGain v
  · simp only [ite_eq_left hv]
    rw [integral_fun_fst (gainH v),gainH_mean,probReal_univ,one_smul]
  · simp only [ite_eq_right hv]
    have hi := (raw_score_fourLp.comp (measurePreserving_snd (μ := standardG))).integrable
    rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,
      integral_fun_snd rawSignScore,rawSignScore_mean,smul_zero,add_zero]

theorem gainSwitch_spare (v : ℝ) :
    (∫ p, p.2*gainSwitch v p ∂planeG) = 0 := by
  by_cases hv : signVariance < splitGain v
  · have he (p : ℝ × ℝ) : p.2*gainSwitch v p = gainH v p.1*p.2 := by
      rw [gainSwitch,ite_eq_left hv,mul_comm]
    simp_rw [he]
    rw [integral_prod_mul (gainH v) (fun x : ℝ => x),integral_id_gaussianReal,mul_zero]
  · have he (p : ℝ × ℝ) : p.2*gainSwitch v p =
        gainMean v * p.2 + p.2*rawSignScore p.2 := by
      rw [gainSwitch,ite_eq_right hv]
      ring
    have hi : Integrable (fun x => x*rawSignScore x) standardG :=
      standardG_memLp.integrable_mul rawSignScore_lp
    simp_rw [he]
    rw [integral_fun_snd (fun x => gainMean v*x+x*rawSignScore x),
      integral_add (std_fourLp.integrable.const_mul _) hi,integral_const_mul,
      integral_id_gaussianReal,rawSignScore_centered,mul_zero,add_zero,smul_zero]

theorem gainT_sum : (∫ p, gainT p * groupSum p ∂groupG) = 0 := by
  have hm : Measurable groupSum := by unfold groupSum; fun_prop
  have h1 : Integrable (fun p : Group3 => p.1*gainSwitch p.1 p.2) groupG :=
    (std_fourLp.comp (measurePreserving_fst (ν := planeG))).second.integrable_mul gainSwitch_four.second
  have h2 : Integrable (fun p : Group3 => p.2.2*gainSwitch p.1 p.2) groupG :=
    (std_fourLp.comp groupRight_preserving).second.integrable_mul gainSwitch_four.second
  have he (p : Group3) : gainT (turnPair p)*groupSum (turnPair p) =
      (2/√2)*(p.1*gainSwitch p.1 p.2)+p.2.2*gainSwitch p.1 p.2 := by
    rw [gainT_rotate,groupSum_rotate]
    ring
  have hx (v : ℝ) : (∫ p, v*gainSwitch v p ∂planeG) = v*gainMean v := by
    rw [integral_const_mul,gainSwitch_first]
  rw [preserved_integral (f := fun p => gainT p * groupSum p)
    turnPair_preserving (gainT_meas.mul hm)]
  simp_rw [he]
  rw [integral_add (h1.const_mul _) h2,integral_const_mul,integral_prod _ h1,integral_prod _ h2]
  simp_rw [hx,gainSwitch_spare,integral_zero,gainMean_centered,mul_zero,add_zero]

theorem gainT_odd (p : Group3) : gainT (-p) = -gainT p := by
  have hs (v : ℝ) : splitGain (-v) = splitGain v := by simp [splitGain,oddGaussianTail_odd]
  simp only [gainT,groupU_neg,hs,oddGaussianTail_odd,gainMean,raw_score_odd,
    Prod.fst_neg,Prod.snd_neg]
  split <;> ring

theorem gainT_mean : (∫ p, gainT p ∂groupG) = 0 := groupOdd_integral gainT_meas gainT_odd

end
end V8.RealModel
