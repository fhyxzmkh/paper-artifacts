import V8Math.GainProfile
import V8Math.GainTriangle

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {f : ℝ → ℝ} {I D q : ℝ}

def gainAdjusted (q : ℝ) (f : ℝ → ℝ) (x : ℝ) := x+capBiasUnit*q*f x

theorem GainProfile.adjusted (p : GainProfile f I D) (q : ℝ) :
    MemLp (gainAdjusted q f) 2 standardG :=
  standardG_memLp.add (p.lp.const_mul _)

theorem GainProfile.reversal (p : GainProfile f I D) (hq : 0 ≤ q) (x : ℝ) :
    |gainAdjusted q f x| ≤ gainAdjusted q f x * signStep x + 2*gainTent (capBiasUnit*q*D) x := by
  have hb := mul_nonneg biasUnit_pos.le hq
  have hh (y : ℝ) (hy : 0 < y) :
      |gainAdjusted q f y| ≤ gainAdjusted q f y+2*gainTent (capBiasUnit*q*D) y := by
    rw [gainTent,abs_of_pos hy,abs_le]
    unfold gainAdjusted
    constructor <;> linarith only [mul_le_mul_of_nonneg_left (p.floor y hy) hb,
      le_max_left (capBiasUnit*q*D-y) 0,le_max_right (capBiasUnit*q*D-y) 0]
  rcases lt_trichotomy x 0 with hx|hx|hx
  · have h := hh (-x) (neg_pos.mpr hx)
    rw [show gainAdjusted q f (-x) = -gainAdjusted q f x by
      rw [gainAdjusted,gainAdjusted,p.odd];ring,abs_neg,gainTent,abs_neg] at h
    rw [signStep,ite_eq_right hx.not_gt,ite_eq_left hx,mul_neg_one,gainTent]
    exact h
  · subst x
    have ho := p.odd 0
    rw [neg_zero] at ho
    simp only [gainAdjusted,show f 0 = 0 by linarith,mul_zero,add_zero,abs_zero,zero_mul,
      zero_add,gainTent]
    exact mul_nonneg (by norm_num) (le_max_right _ _)
  · rw [signStep,ite_eq_left hx,mul_one]
    exact hh x hx

def gainBiasBound (q I D : ℝ) := 1-I*q+capBiasUnit^2*D^2*q^2

theorem GainProfile.absolute (p : GainProfile f I D) (hq : 0 ≤ q) :
    (∫ x, |gainAdjusted q f x| ∂standardG)/capBiasUnit ≤ gainBiasBound q I D := by
  have ht := mul_nonneg (mul_nonneg biasUnit_pos.le hq) p.pos
  have hi := (p.adjusted q).integrable (by norm_num)
  have hj : Integrable (fun x => gainAdjusted q f x*signStep x) standardG :=
    (p.adjusted q).integrable_mul signStep_lp
  have h := integral_mono hi.abs (show Integrable (fun x =>
      gainAdjusted q f x*signStep x+2*gainTent (capBiasUnit*q*D) x) standardG from
    hj.add ((gainTent_int ht).const_mul 2)) (p.reversal hq)
  rw [integral_add hj ((gainTent_int ht).const_mul _),integral_const_mul] at h
  have he (x) : gainAdjusted q f x*signStep x =
      x*signStep x+capBiasUnit*q*(f x*signStep x) := by unfold gainAdjusted;ring
  have hx : Integrable (fun x => x*signStep x) standardG := standardG_memLp.integrable_mul signStep_lp
  have hf : Integrable (fun x => f x*signStep x) standardG := p.lp.integrable_mul signStep_lp
  simp_rw [he] at h
  rw [integral_add hx (hf.const_mul _),integral_const_mul,signStep_first,p.sign] at h
  rw [div_le_iff₀ biasUnit_pos,gainBiasBound]
  linarith only [h,gainTent_bound ht]

end
end V8.RealModel
