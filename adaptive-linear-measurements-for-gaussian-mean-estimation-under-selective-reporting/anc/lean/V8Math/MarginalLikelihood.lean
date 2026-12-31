import V8Math.ProjectionMoments

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def marginalL (L : Ω × ℝ → ℝ) (z : Ω) := ∫ h, L (z,h) ∂standardG

theorem marginalL_lp {L : Ω × ℝ → ℝ} (h : MemLp L 2 (P.prod standardG)) :
    MemLp (marginalL L) 2 P := by
  have hm : AEStronglyMeasurable (marginalL L) P :=
    h.aestronglyMeasurable.integral_prod_right'
  apply (memLp_two_iff_integrable_sq hm).mpr
  apply h.integrable_sq.integral_prod_left.mono' (hm.aemeasurable.pow_const 2).aestronglyMeasurable
  filter_upwards [fiber_lp_ae h] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact fiber_square_le (hz.integrable (by norm_num)) hz.integrable_sq

theorem marginalD_eq {L₁ L₂ : Ω × ℝ → ℝ} (h₁ : MemLp L₁ 2 (P.prod standardG))
    (h₂ : MemLp L₂ 2 (P.prod standardG)) :
    marginalD (commonHalf L₁ L₂) (signedHalf L₁ L₂) =ᵐ[P]
      fun z => ((marginalL L₁ z - 1)^2 + (marginalL L₂ z - 1)^2)/2 := by
  filter_upwards [fiber_lp_ae h₁,fiber_lp_ae h₂] with z h1 h2
  have i₁ := h1.integrable (by norm_num : (1:ENNReal) ≤ 2)
  have i₂ := h2.integrable (by norm_num : (1:ENNReal) ≤ 2)
  unfold marginalD fiberMass commonHalf signedHalf marginalL
  rw [integral_div,integral_sub i₁ i₂,integral_div,integral_add i₁ i₂]
  ring

theorem marginalD_le {L₁ L₂ : Ω × ℝ → ℝ} (h₁ : MemLp L₁ 2 (P.prod standardG))
    (h₂ : MemLp L₂ 2 (P.prod standardG)) {C : ℝ}
    (hd₁ : (∫ z, (marginalL L₁ z - 1)^2 ∂P) ≤ C)
    (hd₂ : (∫ z, (marginalL L₂ z - 1)^2 ∂P) ≤ C) :
    Integrable (marginalD (commonHalf L₁ L₂) (signedHalf L₁ L₂)) P ∧
    (∫ z, marginalD (commonHalf L₁ L₂) (signedHalf L₁ L₂) z ∂P) ≤ C := by
  have i₁ : Integrable (fun z => (marginalL L₁ z - 1)^2) P :=
    ((marginalL_lp h₁).sub (memLp_const 1)).integrable_sq
  have i₂ : Integrable (fun z => (marginalL L₂ z - 1)^2) P :=
    ((marginalL_lp h₂).sub (memLp_const 1)).integrable_sq
  have eq := marginalD_eq h₁ h₂
  refine ⟨((i₁.add i₂).div_const 2).congr eq.symm,?_⟩
  rw [integral_congr_ae eq, integral_div, integral_add i₁ i₂]
  linarith

end
end V8.RealModel
