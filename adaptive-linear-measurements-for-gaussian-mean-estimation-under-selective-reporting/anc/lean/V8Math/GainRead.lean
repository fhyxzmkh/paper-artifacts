import V8Math.GainInfo

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def gainRead (p : Group3) : ℝ × ℝ :=
  (groupU p, if signVariance < splitGain (groupU p) then p.1 else p.2.2)

def gainDecode (w : ℝ × ℝ) :=
  if signVariance < splitGain w.1 then rawSignScore w.2+rawSignScore (√2*w.1-w.2)
    else gainMean w.1+rawSignScore w.2

theorem gainRead_meas : Measurable gainRead := by
  have hu : Measurable groupU := by unfold groupU;fun_prop
  exact hu.prodMk (Measurable.ite (hu gainChoice_meas) measurable_fst measurable_snd.snd)

theorem gainMean_meas : Measurable gainMean := by
  have h := oddGaussianTail_meas
  unfold gainMean
  fun_prop

theorem gainDecode_meas : Measurable gainDecode := by
  apply Measurable.ite (measurable_fst gainChoice_meas)
  · exact (rawSignScore_meas.comp measurable_snd).add (rawSignScore_meas.comp
      ((measurable_fst.const_mul _).sub measurable_snd))
  · exact (gainMean_meas.comp measurable_fst).add (rawSignScore_meas.comp measurable_snd)

theorem gain_feasible (p : Group3) : gainDecode (gainRead p) = gainT p := by
  simp only [gainDecode,gainRead,gainT]
  have he : √2*groupU p-p.1=p.2.1 := by unfold groupU;field_simp;ring
  split <;> simp only [he]

theorem gain_slice_residual (v : ℝ) (f : ℝ × ℝ → ℝ) :
    (∫ p, (gainFull (turnPair (v,p))-gainT (turnPair (v,p)))*
      f (gainRead (turnPair (v,p))) ∂planeG) = 0 := by
  by_cases hv : signVariance < splitGain v
  · have he (p : ℝ × ℝ) :
        (gainFull (turnPair (v,p))-gainT (turnPair (v,p)))*
        f (gainRead (turnPair (v,p))) = f (v,(v+p.1)/√2)*rawSignScore p.2 := by
      simp only [gainFull_rotate,gainT_rotate,gainRead,groupU_turnPair,gainSwitch,ite_eq_left hv,
        add_sub_cancel_left]
      rw [mul_comm]
      rfl
    simp_rw [he]
    rw [integral_prod_mul (fun x => f (v,(v+x)/√2)) rawSignScore,rawSignScore_mean,mul_zero]
  · have he (p : ℝ × ℝ) : (gainFull (turnPair (v,p))-gainT (turnPair (v,p)))*
        f (gainRead (turnPair (v,p))) = (gainH v p.1-gainMean v)*f (v,p.2) := by
      simp only [gainFull_rotate,gainT_rotate,gainRead,groupU_turnPair,gainSwitch,ite_eq_right hv,
        add_sub_add_right_eq_sub]
      rfl
    simp_rw [he]
    rw [integral_prod_mul (fun x => gainH v x-gainMean v) (fun y => f (v,y)),
      integral_sub (gainH_four v).integrable (integrable_const _),gainH_mean,integral_const,
      probReal_univ,one_smul,sub_self,zero_mul]

end
end V8.RealModel
