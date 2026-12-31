import V8Math.UniformBound
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {P : Measure X}
    [IsProbabilityMeasure P] {f : X → ℝ}

theorem kl_tilt_exp (hi : Integrable f P) (he : Integrable (fun x => Real.exp (f x)) P)
    (hn : (∫ x, Real.exp (f x) ∂P) = 1) :
    klDiv P (P.tilted f) = ENNReal.ofReal (-(∫ x, f x ∂P)) := by
  let _ := isProbabilityMeasure_tilted he
  have h₀ : Integrable (llr P P) P := (integrable_zero X ℝ P).congr (llr_self _).symm
  have hl := integrable_llr_tilted_right (Measure.AbsolutelyContinuous.rfl) hi h₀ he
  rw [klDiv_of_ac_of_integrable (absolutelyContinuous_tilted he) hl,
    integral_llr_tilted_right Measure.AbsolutelyContinuous.rfl hi he h₀,
    integral_congr_ae (llr_self _),hn,Real.log_one,probReal_univ,probReal_univ]
  simp

theorem map_eq_of_bounded_tests {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {T S : X → Y} (mt : Measurable T) (ms : Measurable S)
    (he : ∀ g : Y → ℝ, Measurable g → UniformBound g →
      (∫ x, g (T x) ∂P) = ∫ x, g (S x) ∂Q) :
    P.map T = Q.map S := by
  ext u hu
  rw [Measure.map_apply mt hu,Measure.map_apply ms hu]
  let g := u.indicator (fun _ => (1:ℝ))
  have hb : UniformBound g := by
    refine ⟨1,zero_le_one,fun y => ?_⟩
    by_cases h : y ∈ u <;> simp [g,h]
  have h := he g (measurable_const.indicator hu) hb
  change (∫ x, (T ⁻¹' u).indicator (fun _ => (1:ℝ)) x ∂P) =
    ∫ x, (S ⁻¹' u).indicator (fun _ => (1:ℝ)) x ∂Q at h
  rw [integral_indicator (mt hu),integral_indicator (ms hu),setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

theorem kl_map_tilt {T S : X → Y} (mt : Measurable T) (ms : Measurable S)
    (hi : Integrable f P) (he : Integrable (fun x => Real.exp (f x)) P)
    (hn : (∫ x, Real.exp (f x) ∂P) = 1)
    (hw : ∀ g : Y → ℝ, Measurable g → UniformBound g →
      (∫ x, Real.exp (f x)*g (T x) ∂P) = ∫ x, g (S x) ∂P) :
    klDiv (P.map T) (P.map S) ≤ ENNReal.ofReal (-(∫ x, f x ∂P)) := by
  let _ := isProbabilityMeasure_tilted he
  have h : (P.tilted f).map T = P.map S := by
    apply map_eq_of_bounded_tests mt ms
    intro g mg hg
    rw [integral_tilted,hn]
    simp only [div_one,smul_eq_mul]
    exact hw g mg hg
  rw [← h,← kl_tilt_exp hi he hn]
  exact klDiv_map_le _ _ mt

end
end V8.RealModel
