import V8Math.LiftEnergy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {B : κ → Option ι → ℝ}
  {L : (κ → ℝ) → ℝ} {t : ℝ}

theorem tail_numeric {x : ℝ} (hx : 0 < x) (he : x ≤ 0.01) :
    ((1+0.138^2:ℝ)^19-1)/((0.35/x)^2*((0.35/x)^2-1)) ≤ (5.37*x^2)^2 := by
  have hR : 1 < 0.35/x := (lt_div_iff₀ hx).mpr (by linarith)
  have h1 : 0 < (0.35/x)^2-1 := by nlinarith
  rw [div_le_iff₀ (by positivity : 0 < (0.35/x)^2*((0.35/x)^2-1)),
    show (5.37*x^2)^2*((0.35/x)^2*((0.35/x)^2-1)) = 5.37^2*0.35^2*(0.35^2-x^2) by
      field_simp]
  have h2 : (1+0.138^2:ℝ)^19-1 ≤ 5.37^2*0.35^2*(0.35^2-0.01^2) := by norm_num
  exact h2.trans (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl
    (pow_le_pow_left₀ hx.le he 2)) (by positivity))

theorem liftTail_bound (ho : OrthoRows B)
    (hl : ∀ i, leverage B (some i) ≤ 1/2) (hr : reportTrace B ≤ 19)
    (ht : 0 < |t|) (he : |t| ≤ 0.01) : ‖liftTail ho t‖ ≤ 5.37*t^2 := by
  have h := (liftTail_sq ho hl hr ht he).trans (tail_numeric ht he)
  rw [sq_abs] at h
  exact le_of_sq_le_sq h (by positivity)

theorem liftTail_ae (ho : OrthoRows B) (hi : MemLp L 2 (gaussianRows κ))
    (hc : ConditionalView (projectRows B) (signInput ι 0) (inputLikelihood t) L) :
    liftTail ho t =ᵐ[gaussianRows κ] fun z => ((L z-1-reportLinear ho t z:ℝ):ℂ) := by
  rw [liftTail_eq]
  filter_upwards [Lp.coeFn_sub (likelihoodLift ho t 1-liftDegree ho t 0) (liftDegree ho t 1),
    Lp.coeFn_sub (likelihoodLift ho t 1) (liftDegree ho t 0),
    likelihoodLift_one ho hi hc,liftDegree_zero ho t,liftDegree_one ho t] with x h1 h2 h3 h4 h5
  simp only [h1,Pi.sub_apply,h2,h3,h4,h5,Complex.ofReal_sub,Complex.ofReal_one]

theorem liftTail_real (ho : OrthoRows B)
    (hl : ∀ i, leverage B (some i) ≤ 1/2) (hr : reportTrace B ≤ 19)
    (ht : 0 < |t|) (he : |t| ≤ 0.01) (hi : MemLp L 2 (gaussianRows κ))
    (hc : ConditionalView (projectRows B) (signInput ι 0) (inputLikelihood t) L) :
    (∫ z, (L z-1-reportLinear ho t z)^2 ∂gaussianRows κ) ≤ (5.37*t^2)^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (liftTail_bound ho hl hr ht he) 2
  rw [← complexLp_energy] at h
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [liftTail_ae ho hi hc] with z hz
  rw [hz,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end
end V8.RealModel
