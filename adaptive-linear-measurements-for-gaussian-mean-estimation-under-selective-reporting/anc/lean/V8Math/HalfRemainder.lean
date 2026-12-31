import V8Math.TailGap

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def halfRest (t x : ℝ) :=
  shiftGap (t*halfUnit) x - t*tailGap (t*halfUnit) x

def halfLead (x : ℝ) := gaussianAverage halfNoise halfNoise rawSignScore x
def halfPoly (t x : ℝ) := t*halfLead x+t^2*halfQuadratic x

theorem halfRest_lp (t : ℝ) : MemLp (halfRest t) 2 standardG :=
  (shiftGap_lp _).sub ((tailGap_lp _).const_mul t)

theorem halfLead_lp : MemLp halfLead 2 standardG :=
  gaussianAverage_lp halfNoise_rotation rawSignScore_lp

theorem halfPoly_lp (t : ℝ) : MemLp (halfPoly t) 2 standardG :=
  (halfLead_lp.const_mul t).add (halfQuadratic_lp.const_mul (t^2))

theorem half_expansion (t x : ℝ) :
    gaussianAverage halfNoise halfNoise (signalExcess t) x =
      halfPoly t x + halfRest t x := by
  rw [half_excess,halfPoly,halfLead,half_raw_eq,halfRest,shiftGap,tailGap,halfQuadratic,
    tiltTranslate,show shiftLikelihood 0 x = 1 by simp [shiftLikelihood],← halfUnit]
  ring

theorem halfUnit_bound : halfUnit ≤ 0.565 := by
  have he : halfUnit^2 = capBiasUnit^2/2 := by
    rw [halfUnit,mul_pow,halfNoise_square]
    ring
  nlinarith [biasUnit_bounds.2.1]

theorem half_parameter {t : ℝ} (ht : 0 < t) (he : t ≤ 0.01) :
    0 < t*halfUnit ∧ t*halfUnit ≤ 0.01 :=
  ⟨mul_pos ht halfUnit_pos,by nlinarith [halfUnit_bound]⟩

theorem small_shift_gap {a : ℝ} (ha : 0 < a) (hu : a ≤ 0.01) :
    gNorm (shiftGap a) ≤ 0.41*a^3 := by
  have h1 := mul_le_mul_of_nonneg_left (small_half_exp ha.le hu)
    (show 0 ≤ a^3 by positivity)
  have h2 : (2.44:ℝ) ≤ √6 := Real.le_sqrt_of_sq_le (by norm_num)
  refine (shiftGap_bound ha.le).trans ((div_le_iff₀ (by positivity : (0:ℝ)<√6)).mpr ?_)
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (show 0 ≤ a^3 by positivity),
    show 0 ≤ a^3 by positivity]

theorem halfRest_bound {t : ℝ} (ht : 0 < t) (he : t ≤ 0.01) :
    gNorm (halfRest t) ≤ 0.7*t^3 := by
  obtain ⟨h0,hu⟩ := half_parameter ht he
  have h := gNorm_sub (shiftGap_lp (t*halfUnit)) ((tailGap_lp (t*halfUnit)).const_mul t)
  rw [gNorm_mul,abs_of_pos ht] at h
  refine h.trans ((add_le_add (small_shift_gap h0 hu)
    (mul_le_mul_of_nonneg_left (tailGap_bound h0 hu) ht.le)).trans ?_)
  have hi : 0.41*halfUnit^3+3.53/2*halfUnit^2 ≤ 0.7 := by
    linarith only [pow_le_pow_left₀ halfUnit_pos.le halfUnit_bound 2,
      pow_le_pow_left₀ halfUnit_pos.le halfUnit_bound 3]
  linarith only [mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ t^3)]

theorem halfQuadratic_norm : gNorm halfQuadratic ≤ 0.267 := by
  rw [gNorm,Real.sqrt_le_iff]
  exact ⟨by norm_num,halfQuadratic_bound.le⟩

theorem half_linearization {t : ℝ} (ht : 0 < t) (he : t ≤ 0.01) :
    gNorm (fun x => gaussianAverage halfNoise halfNoise (signalExcess t) x -
      t*gaussianAverage halfNoise halfNoise rawSignScore x) ≤ 0.28*t^2 := by
  have e (x : ℝ) : gaussianAverage halfNoise halfNoise (signalExcess t) x -
      t*gaussianAverage halfNoise halfNoise rawSignScore x = t^2*halfQuadratic x+halfRest t x := by
    rw [half_expansion,halfPoly,halfLead]
    ring
  simp_rw [e]
  refine (gNorm_add (halfQuadratic_lp.const_mul (t^2)) (halfRest_lp t)).trans ?_
  rw [gNorm_mul,abs_of_nonneg (sq_nonneg _)]
  linarith only [halfRest_bound ht he,mul_le_mul_of_nonneg_left halfQuadratic_norm (sq_nonneg t),
    mul_le_mul_of_nonneg_right he (sq_nonneg t),sq_nonneg t]

end
end V8.RealModel
