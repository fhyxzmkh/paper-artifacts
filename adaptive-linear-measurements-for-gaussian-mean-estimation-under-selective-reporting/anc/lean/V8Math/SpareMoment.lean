import V8Math.DensityCeiling
import V8Math.SwitchVariation
import V8Math.RmsBound

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def spareValue (t x : ℝ) := capScore 2 (x-√2*t)
def spareScale (t : ℝ) := 2*capBiasUnit*|t|

variable {P : Measure ℝ} {t : ℝ}

theorem spareValue_meas (t : ℝ) : Measurable (spareValue t) :=
  (capScore_continuous 2).measurable.comp (measurable_id'.sub_const _)

theorem spareValue_change (t x : ℝ) :
    |spareValue t x - capScore 2 x| ≤ spareScale t := by
  apply (twoScore_lip _ _).trans
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,
    abs_of_pos (by positivity : (0:ℝ)<√2),spareScale]
  exact le_of_eq (by linear_combination capBiasUnit*|t| * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))

theorem spare_reference (t : ℝ) : RmsBound standardG (spareValue t)
    (√pairScoreVariance+spareScale t) := by
  have hs : 0 ≤ spareScale t := by
    have h := biasUnit_pos
    unfold spareScale
    positivity
  have h1 : RmsBound standardG (capScore 2) (√pairScoreVariance) :=
    ⟨(capScore_fourLp _).second,by rw [rms,capScore_two_second]⟩
  have h2 : RmsBound standardG (fun x => spareValue t x - capScore 2 x) (spareScale t) :=
    RmsBound.of_uniform probReal_univ.le ((spareValue_meas t).sub (capScore_continuous 2).measurable)
      hs (ae_of_all _ (spareValue_change t))
  simpa only [add_sub_cancel] using h1.add h2

theorem spare_norm (hp : DensityCeiling P standardG (1.01^2)) (ht : |t| ≤ 0.021) :
    RmsBound P (spareValue t) 0.29 := by
  have h := spare_reference t
  have h1 : √pairScoreVariance ≤ 0.246 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,pairScoreVariance_band.2.le.trans (by norm_num)⟩
  have h2 : capBiasUnit ≤ 0.798 := by nlinarith [biasUnit_bounds.2.1]
  have h3 : spareScale t ≤ 2*0.798*0.021 :=
    mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) ht (abs_nonneg _) (by norm_num)
  refine ⟨hp.lp h.lp,?_⟩
  apply le_of_sq_le_sq _ (by norm_num)
  rw [rms_sq]
  refine (hp.integral h.lp.integrable_sq (fun _ => sq_nonneg _)).trans ?_
  rw [← rms_sq]
  have h4 := h.bound.trans (add_le_add h1 h3)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rms_nonneg _ _) h4 2)
    (by norm_num : (0:ℝ) ≤ 1.01^2)).trans (by norm_num)

theorem RmsBound.abs_mean {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {f : Ω → ℝ} {M : ℝ} (h : RmsBound Q f M) :
    (∫ x, |f x| ∂Q) ≤ M := by
  have hi : MemLp (fun x => |f x|) 2 Q := h.lp.norm
  have hs := integral_cauchy hi (memLp_const (1:ℝ))
  simp only [mul_one,sq_abs,one_pow,integral_const,probReal_univ,one_smul,Real.sqrt_one] at hs
  exact ((le_abs_self _).trans hs).trans h.bound

variable [IsProbabilityMeasure P]

theorem jumpFirst_mean (hp : DensityCeiling P standardG (1.01^2)) (ht : |t| ≤ 0.021) :
    (∫ x, jumpFirst (x-√2*t) ∂P) ≤ 2*capBiasUnit+0.29 := by
  have h := spare_norm hp ht
  change (∫ x, 2*capBiasUnit+|spareValue t x| ∂P) ≤ _
  rw [integral_add (integrable_const _) (h.lp.integrable (by norm_num)).abs,integral_const,
    probReal_univ,one_smul]
  exact add_le_add le_rfl h.abs_mean

theorem jumpSecond_mean (hp : DensityCeiling P standardG (1.01^2)) (ht : |t| ≤ 0.021) :
    (∫ x, jumpSecond (x-√2*t) ∂P) ≤ capBiasUnit^2+(capBiasUnit+0.29)^2 := by
  have h := spare_norm hp ht
  have h1 : MemLp (fun x => |spareValue t x|) 2 P := h.lp.norm
  have h2 : MemLp (fun x => capBiasUnit+|spareValue t x|) 2 P := (memLp_const _).add h1
  change (∫ x, capBiasUnit^2+(capBiasUnit+|spareValue t x|)^2 ∂P) ≤ _
  rw [integral_add (integrable_const _) h2.integrable_sq,integral_const,probReal_univ,one_smul]
  apply add_le_add le_rfl
  have h3 := (rms_const P capBiasUnit).trans_eq
    (show |capBiasUnit| * √(P.real univ) = capBiasUnit by
      rw [abs_of_pos biasUnit_pos,probReal_univ,Real.sqrt_one,mul_one])
  have h4 : rms P (fun x => |spareValue t x|) ≤ 0.29 := by
    simpa only [rms,sq_abs] using h.bound
  rw [← rms_sq]
  exact pow_le_pow_left₀ (rms_nonneg _ _)
    ((rms_add (memLp_const _) h1).trans (add_le_add h3 h4)) _

end
end V8.RealModel
