import V8Math.CapBL
import V8Math.SignalScalar

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {B : κ → Option ι → ℝ}
  {L : (κ → ℝ) → ℝ} {t : ℝ}

def likelihoodLift (ho : OrthoRows B) (t : ℝ) (ζ : ℂ) : ComplexL2 κ :=
  projectedProduct ho (cap_one_lp (signalC_lp t ζ))

theorem likelihoodLift_event (ho : OrthoRows B) (t : ℝ) (ζ : ℂ)
    {s : Set (κ → ℝ)} (hs : MeasurableSet s) :
    (∫ z in s, likelihoodLift ho t ζ z ∂gaussianRows κ) =
      ∫ r in projectRows B ⁻¹' s, ∏ i, (1+ζ*(signalExcess t (r.1 i):ℂ)) ∂signInput ι 0 :=
  projectedProduct_event ho (cap_one_lp (signalC_lp t ζ)) hs

theorem likelihoodLift_one (ho : OrthoRows B) (hi : MemLp L 2 (gaussianRows κ))
    (hc : ConditionalView (projectRows B) (signInput ι 0) (inputLikelihood t) L) :
    likelihoodLift ho t 1 =ᵐ[gaussianRows κ] fun z => (L z:ℂ) := by
  let _ := signInput_prob ι (show |(0:ℝ)| ≤ 1 by norm_num)
  have hL : MemLp (fun z => (L z:ℂ)) 2 (gaussianRows κ) := hi.ofReal
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp _).integrable (by norm_num)) (hL.integrable (by norm_num))
  intro s hs _
  rw [likelihoodLift_event ho _ _ hs,integral_complex_ofReal,
    conditionalView_integral (projection_reference ho) hc
      ((inputLikelihood_lp _ _).integrable (by norm_num)) hs,← integral_complex_ofReal]
  simp [inputLikelihood,sampleLikelihood,signalExcess]

theorem likelihoodLift_one_energy (ho : OrthoRows B) (hi : MemLp L 2 (gaussianRows κ))
    (hc : ConditionalView (projectRows B) (signInput ι 0) (inputLikelihood t) L) :
    (∫ z, ‖likelihoodLift ho t 1 z‖^2 ∂gaussianRows κ) = ∫ z, L z^2 ∂gaussianRows κ := by
  apply integral_congr_ae
  filter_upwards [likelihoodLift_one ho hi hc] with z hz
  rw [hz,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem projected_likelihood_mass (ht : |t| ≤ 1)
    (hd : ProjectedDensity (projectRows B) (signInput ι t) (gaussianRows κ) L) :
    (∫ z, L z ∂gaussianRows κ) = 1 := by
  let _ := signInput_prob ι ht
  have he := (density_change_variables (g := fun _ => (1:ℝ)) (projectRows_meas _) hd
    measurable_const (integrable_const _)).2
  simpa only [Function.comp_def,integral_const,probReal_univ,one_smul,one_mul] using he.symm

theorem likelihood_centered (hi : MemLp L 2 (gaussianRows κ))
    (hm : (∫ z, L z ∂gaussianRows κ) = 1) :
    (∫ z, (L z-1)^2 ∂gaussianRows κ) = (∫ z, L z^2 ∂gaussianRows κ)-1 := by
  have he (z) : (L z-1)^2 = (L z^2-2*L z)+1 := by ring
  have hh := (hi.integrable (by norm_num)).const_mul 2
  have hk : Integrable (fun z => L z^2-2*L z) (gaussianRows κ) := hi.integrable_sq.sub hh
  simp_rw [he]
  rw [integral_add hk (integrable_const _),integral_sub hi.integrable_sq hh,integral_const_mul,
    hm,integral_const,probReal_univ,one_smul]
  ring

end
end V8.RealModel
