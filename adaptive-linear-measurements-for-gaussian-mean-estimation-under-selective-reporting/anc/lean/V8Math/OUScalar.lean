import V8Math.OUFisher
import V8Math.PlaneRotation

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem angleHeat_integral {f : ℝ → ℝ} (mf : Measurable f) (hi : Integrable f standardG) (t : ℝ) :
    (∫ x, angleHeat 1 f t x ∂standardG) = ∫ x, f x ∂standardG := by
  have hp := measurePreserving_fst.comp (planeRotate_preserving (Real.cos_sq_add_sin_sq t))
  have hh := hp.integrable_comp_of_integrable hi
  rw [preserved_integral hp mf,integral_prod (fun p => f ((Prod.fst ∘ planeRotate (Real.cos t) (Real.sin t)) p)) hh]
  simp only [angleHeat,heatArg,mul_one,Function.comp_apply,planeRotate]

def scalarMean (u : HeatDatum) := ∫ x, x*u.f x ∂standardG
def scalarEntropy (u : HeatDatum) (t : ℝ) :=
  ∫ x, angleHeat 1 u.f t x * heatLog 1 u t x ∂standardG
def scalarInfo (u : HeatDatum) (t : ℝ) :=
  ∫ x, angleHeat 1 u.f t x * heatD 1 u t x^2 ∂standardG

theorem scalarMean_eq (u : HeatDatum) (t : ℝ) :
    (∫ x, angleHeat 1 u.f t x * heatD 1 u t x ∂standardG) = scalarMean u := by
  have he (x) : angleHeat 1 u.f t x * heatD 1 u t x = angleHeat 1 u.d t x :=
    mul_div_cancel₀ _ (angleHeat_pos 1 u t x).ne'
  have hi := u.db.integrable (μ := standardG) u.dc.measurable
  simp_rw [he]
  rw [angleHeat_integral u.dc.measurable hi]
  exact (gaussian_stein (u.fb.integrable u.fc.measurable) hi (u.fb.mul_integrable
    u.fc.measurable (standardG_memLp.integrable (by norm_num))) u.fd).symm

theorem scalarInfo_nonneg (u : HeatDatum) (t : ℝ) : 0 ≤ scalarInfo u t :=
  integral_nonneg fun _ => mul_nonneg (angleHeat_pos 1 u _ _).le (sq_nonneg _)

theorem scalarEntropy_initial (u : HeatDatum) :
    scalarEntropy u 0 = ∫ x, u.f x * Real.log (u.f x) ∂standardG := by
  simp only [scalarEntropy,heatLog,angleHeat_zero]

theorem scalarEntropy_final (u : HeatDatum) (hu : (∫ x, u.f x ∂standardG) = 1) :
    scalarEntropy u (π/2) = 0 := by
  simp only [scalarEntropy,heatLog,angleHeat_final,one_mul,hu,Real.log_one,integral_zero]

variable {I : Type} [Fintype I]

theorem ouValue_mass {u : I → HeatDatum} (hu : ∀ i, (∫ x, (u i).f x ∂standardG) = 1) (t : ℝ) :
    (∫ x, ouValue u t x ∂gaussianRows I) = 1 := by
  simp_rw [ouValue_eq]
  rw [gaussianRows,integral_fintype_prod_eq_prod (fun i => angleHeat 1 (u i).f t)]
  simp only [fun i => angleHeat_integral (u i).fc.measurable
    ((u i).fb.integrable (u i).fc.measurable) t,hu,Finset.prod_const_one]

theorem ouEntropy_final {n : ℕ} (B : Fin n → I → ℝ) {u : I → HeatDatum}
    (hu : ∀ i, (∫ x, (u i).f x ∂standardG) = 1) : ouEntropy B u (π/2) = 0 := by
  have he : ouValue u (π/2) = fun _ => 1 := by
    funext x
    simp only [ouValue_eq,angleHeat_final,one_mul,hu,Finset.prod_const_one]
  simp only [ouEntropy,ouDensity,he,spanAverage_const,Real.log_one,one_mul,integral_zero]

end
end V8.RealModel
