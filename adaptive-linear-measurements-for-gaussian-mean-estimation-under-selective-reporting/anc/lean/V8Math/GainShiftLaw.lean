import V8Math.GainTranslation

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : Ω → Ω} {X L : Ω → ℝ} {d t : ℝ}

structure GainShiftLaw {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Ω → Ω) (X L : Ω → ℝ) (d t : ℝ) : Prop where
  meas : Measurable U
  density : ProjectedDensity U P P L
  score : MemLp X 2 P
  like : MemLp L 2 P
  center : (∫ x, X x ∂P) = 0
  second : (∫ x, X x^2 ∂P) = d
  power : (∫ x, L x^2 ∂P) = Real.exp (d*t^2)
  drift : (∫ x, X x*L x ∂P) = d*t

def gainError (t : ℝ) (X L : Ω → ℝ) (x : Ω) := L x-1-t*X x

theorem GainShiftLaw.error_lp (h : GainShiftLaw P U X L d t) :
    MemLp (gainError t X L) 2 P :=
  (h.like.sub (memLp_const _)).sub (h.score.const_mul _)

theorem GainShiftLaw.error_sq (h : GainShiftLaw P U X L d t) :
    (∫ x, gainError t X L x^2 ∂P) = Real.exp (d*t^2)-1-d*t^2 := by
  have he (x) : gainError t X L x^2 =
      (L x-1)^2+t^2*X x^2+(-2*t)*(X x*L x)+(2*t)*X x+0 := by unfold gainError;ring
  have hi : Integrable (fun x => (L x-1)^2) P := (h.like.sub (memLp_const _)).integrable_sq
  have hj : Integrable (fun x => X x*L x) P := h.score.integrable_mul h.like
  simp_rw [he]
  rw [integral_five hi (h.score.integrable_sq.const_mul _) (hj.const_mul _)
    ((h.score.integrable (by norm_num)).const_mul _) (integrable_const _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_zero,mean_sq_center h.like,
    h.density.unit_mass h.meas,h.center,h.power,h.second,h.drift]
  ring

theorem GainShiftLaw.test {f : Ω → ℝ} (h : GainShiftLaw P U X L d t)
    (mf : Measurable f) (hf : MemLp f 2 P) (hz : (∫ x, f x*X x ∂P) = 0) :
    |(∫ x, f (U x) ∂P)-(∫ x, f x ∂P)| ≤
      √(∫ x, f x^2 ∂P)*√(Real.exp (d*t^2)-1-d*t^2) := by
  have hi : Integrable (fun x => f x*L x) P := hf.integrable_mul h.like
  have hj : Integrable (fun x => f x*X x) P := hf.integrable_mul h.score
  have hk : Integrable (fun x => f x*L x-f x) P := hi.sub (hf.integrable (by norm_num))
  have he (x) : f x*gainError t X L x = f x*L x-f x-t*(f x*X x) := by
    unfold gainError;ring
  have hs := integral_cauchy hf h.error_lp
  rw [h.error_sq] at hs
  simp_rw [he] at hs
  rw [integral_sub hk (hj.const_mul _),integral_sub hi (hf.integrable (by norm_num)),
    integral_const_mul,hz,mul_zero,sub_zero] at hs
  rw [h.density.expect h.meas mf]
  exact hs

end
end V8.RealModel
