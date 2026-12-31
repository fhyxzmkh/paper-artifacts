import V8Math.CenterPost

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {u η : ℝ} {r : Option I → ℝ}

def fairTarget (r : Option I → ℝ) (v : ℝ) (p : Bool × ((I → ℝ) × ℝ)) :=
  fairSign p+v*fairDir r p

theorem fairDir_meas (r : Option I → ℝ) : Measurable (fairDir r) :=
  (centerAxis_meas r).comp measurable_snd

theorem fairTarget_meas (r : Option I → ℝ) (v : ℝ) : Measurable (fairTarget r v) :=
  fairSign_meas.add ((fairDir_meas r).const_mul _)

theorem fairTarget_lp (hp : CenterAlt P u η) (hq : CenterAlt Q u η)
    (r : Option I → ℝ) (v : ℝ) : MemLp (fairTarget r v) 2 (centerPair I P Q) :=
  (fairSign_lp _ _).add ((fairDir_lp hp hq r).const_mul _)

theorem fairDir_second (hp : CenterAlt P u η) (hq : CenterAlt Q u η)
    (hr : rowRead r r = 1) :
    (∫ p, fairDir r p^2 ∂centerPair I P Q) = 1-(1-r none^2)*u^2 := by
  rw [fairLaw_mean ((fairDir_meas r).pow_const (2:ℕ)) (fairDir_lp hp hq r).integrable_sq]
  change ((∫ x, centerAxis r x^2 ∂centerInput I P)+(∫ x, centerAxis r x^2 ∂centerInput I Q))/2 = _
  rw [hp.axis_second r hr,hq.axis_second r hr]
  ring

theorem fairDir_cross (hp : CenterAlt P u η) (hq : CenterAlt Q u η) (r : Option I → ℝ) :
    (∫ p, fairSign p*fairDir r p ∂centerPair I P Q) = 0 := by
  have hm : Measurable (fun p => fairSign p*fairDir r p) := fairSign_meas.mul (fairDir_meas _)
  rw [fairLaw_mean hm ((fairSign_lp _ _).integrable_mul (fairDir_lp hp hq r))]
  change ((∫ x, 1*centerAxis r x ∂centerInput I P)+(∫ x, -1*centerAxis r x ∂centerInput I Q))/2 = 0
  rw [integral_const_mul,integral_const_mul,hp.axis_mean,hq.axis_mean]
  norm_num

theorem fairTarget_lower (hp : CenterAlt P u η) (hq : CenterAlt Q u η)
    (hr : rowRead r r = 1) (v : ℝ) :
    1+(1-u^2)*v^2 ≤ ∫ p, fairTarget r v p^2 ∂centerPair I P Q := by
  have hv : MemLp (fun p => v*fairDir r p) 2 (centerPair I P Q) :=
    (fairDir_lp hp hq r).const_mul v
  have hs (p : Bool × ((I → ℝ) × ℝ)) : fairSign p^2 = 1 := by
    unfold fairSign;split <;> norm_num
  have he (p) : fairSign p*(v*fairDir r p) = v*(fairSign p*fairDir r p) := by ring
  unfold fairTarget
  rw [mean_sq_sum (fairSign_lp _ _) hv]
  simp_rw [hs,mul_pow,he]
  rw [integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,
    fairDir_cross hp hq,fairDir_second hp hq hr]
  linarith only [sq_nonneg (v*r none*u)]

end
end V8.RealModel
