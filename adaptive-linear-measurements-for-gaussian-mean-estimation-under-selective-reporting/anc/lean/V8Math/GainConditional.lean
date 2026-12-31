import V8Math.GainFourth
import V8Math.PairLinear

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def signPairSum (v x : ℝ) := signStep (v+x)-signStep (-v+x)
def gainH (v x : ℝ) := rawSignScore ((v+x)/√2)+rawSignScore ((v-x)/√2)
def gainMean (v : ℝ) := √2*capBiasUnit*v-2*oddGaussianTail v

theorem shifted_sign_lp (v : ℝ) : MemLp (fun x => signStep (v+x)) 2 standardG :=
  MemLp.of_bound (signStep_meas.comp (measurable_id'.const_add v)).aestronglyMeasurable 1
    (ae_of_all _ fun _ => signStep_bound _)

theorem signPairSum_lp (v : ℝ) : MemLp (signPairSum v) 2 standardG :=
  (shifted_sign_lp v).sub (shifted_sign_lp (-v))

theorem signPairSum_mean (v : ℝ) : (∫ x, signPairSum v x ∂standardG) = 2*oddGaussianTail v := by
  unfold signPairSum
  rw [integral_sub (normal_sign_int _) (normal_sign_int _),
    normal_sign_mean,normal_sign_mean,oddGaussianTail_odd]
  ring

theorem signPairSum_sq (v : ℝ) :
    (∫ x, signPairSum v x^2 ∂standardG) = 4*|oddGaussianTail v| := by
  have h := shifted_sign_lp v
  have k := shifted_sign_lp (-v)
  have hi : Integrable (fun x => signStep (v+x)^2+signStep (-v+x)^2) standardG :=
    h.integrable_sq.add k.integrable_sq
  have hj : Integrable (fun x => signStep (v+x)*signStep (-v+x)) standardG := h.integrable_mul k
  have he (x) : signPairSum v x^2 = signStep (v+x)^2+signStep (-v+x)^2-
      2*(signStep (v+x)*signStep (-v+x)) := by unfold signPairSum;ring
  simp_rw [he]
  rw [integral_sub hi (hj.const_mul _),integral_add h.integrable_sq k.integrable_sq,
    integral_const_mul,normal_sign_square,normal_sign_square,pairQ_formula,pairQ]
  ring

theorem gainH_eq (v x : ℝ) :
    gainH v x = √2*capBiasUnit*v-signPairSum v x := by
  have he : 0 < 1/√(2:ℝ) := by positivity
  have h : √(2:ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs (y : ℝ) : signStep (y/√2) = signStep y := by
    rw [← one_div_mul_eq_div,signStep_positive_scale he]
  rw [gainH,rawSignScore,rawSignScore,signPairSum,hs,hs,show v-x = -(-v+x) by ring,
    signStep_odd]
  field_simp
  linear_combination -capBiasUnit*v*h

theorem gainH_four (v : ℝ) : FourthLp (gainH v) standardG := by
  have h (t : ℝ) : FourthLp (fun x => signStep (t+x)) standardG :=
    FourthLp.of_bound ⟨1,zero_le_one,fun _ => signStep_bound _⟩
      (signStep_meas.comp (measurable_id'.const_add _))
  have hs : FourthLp (signPairSum v) standardG := by
    simpa only [neg_one_mul,← sub_eq_add_neg,signPairSum] using! (h v).add ((h (-v)).scale (-1))
  rw [funext (gainH_eq v)]
  simpa only [neg_one_mul,← sub_eq_add_neg] using!
    (FourthLp.const (√2*capBiasUnit*v)).add (hs.scale (-1))

end
end V8.RealModel
