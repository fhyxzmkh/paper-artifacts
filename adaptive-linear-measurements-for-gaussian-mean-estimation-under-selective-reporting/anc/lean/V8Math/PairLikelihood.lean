import V8Math.PairSigns

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def pairOffset (t : ℝ) := 2*(t*halfUnit)

theorem pairOffset_eq (t : ℝ) : pairOffset t = √2*(t*capBiasUnit) := by
  have e : 2*halfNoise = √2 := by
    have h : (2*halfNoise)^2 = (√2)^2 := by
      rw [mul_pow,halfNoise_square,Real.sq_sqrt (by norm_num)]
      norm_num
    exact (sq_eq_sq₀ (mul_nonneg (by norm_num) halfNoise_pos.le) (Real.sqrt_nonneg _)).mp h
  rw [pairOffset,halfUnit,← e]
  ring

theorem pairOffset_sq (t : ℝ) : pairOffset t ^ 2 = 4*t^2/π := by
  rw [pairOffset,mul_pow,mul_pow,halfUnit_sq]
  ring

theorem signWeight_halfScale (t x : ℝ) : signWeight t (halfNoise*x) = signWeight t x := by
  have h := halfNoise_pos
  have he : halfNoise*x < 0 ↔ x < 0 := by simpa using (show halfNoise*x < halfNoise*0 ↔ x < 0 from mul_lt_mul_iff_right₀ h)
  simp [signWeight,signStep,mul_pos_iff_of_pos_left h,he]

theorem pairWeight_identity (t x : ℝ) :
    pairMarginal (signWeight t) x = pairWeight t x := by
  have e (y : ℝ) : pairRotated (signWeight t) (x,y) =
      signWeight t (x+y) * signWeight t (x-y) := by
    simp only [pairRotated,planeRotate,← mul_add,← mul_sub,signWeight_halfScale]
  unfold pairMarginal
  simp_rw [e]
  exact signWeight_pair _ _

theorem pair_likelihood_product (t x y : ℝ) :
    pairRotated (signalLikelihood t) (x,y) = shiftLikelihood (pairOffset t) x *
      pairRotated (signWeight t) (x-pairOffset t,y) := by
  have h0 : halfNoise*pairOffset t = t*capBiasUnit := by
    rw [pairOffset]
    linarith only [half_scale t]
  have h (z : ℝ) : halfNoise*x+z-t*capBiasUnit = halfNoise*(x-pairOffset t)+z := by
    linarith only [h0]
  have hs : shiftLikelihood (t*capBiasUnit) (halfNoise*x+halfNoise*y) *
      shiftLikelihood (t*capBiasUnit) (halfNoise*x-halfNoise*y) =
      shiftLikelihood (pairOffset t) x := by
    have hu := shiftLikelihood_rotate halfNoise_rotation (pairOffset t)
      (planeRotate halfNoise halfNoise (x,y))
    rw [planeRotate_involution halfNoise_rotation _,h0] at hu
    exact hu.symm
  simp only [pairRotated,planeRotate,signalLikelihood]
  rw [mul_mul_mul_comm,hs,h,show halfNoise*x-halfNoise*y-t*capBiasUnit =
    halfNoise*(x-pairOffset t)-halfNoise*y by linarith only [h0]]

theorem pair_likelihood (t : ℝ) :
    pairMarginal (signalLikelihood t) = tiltTranslate (pairOffset t) (pairWeight t) := by
  funext x
  rw [tiltTranslate,← pairWeight_identity,pairMarginal,pairMarginal]
  simp_rw [pair_likelihood_product]
  rw [integral_const_mul]

end
end V8.RealModel
