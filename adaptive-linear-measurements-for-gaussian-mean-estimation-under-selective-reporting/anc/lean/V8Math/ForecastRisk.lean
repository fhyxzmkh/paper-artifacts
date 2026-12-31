import V8Math.Forecast
import V8Math.IndependentPowers

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {T : X → Y} {P : Measure X} {f g : X → ℝ} {b : Y → ℝ}

theorem forecast_mse (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ x, (g x-f x)^2 ∂P) = (∫ x, g x^2 ∂P)+(∫ x, f x^2 ∂P)-
      2*(∫ x, g x*f x ∂P) := by
  have hi : Integrable (fun x => g x^2+f x^2) P := hg.integrable_sq.add hf.integrable_sq
  have hj : Integrable (fun x => g x*f x) P := hg.integrable_mul hf
  have he (x) : (g x-f x)^2 = (g x^2+f x^2)-2*(g x*f x) := by ring
  simp_rw [he]
  rw [integral_sub hi (hj.const_mul _),integral_add hg.integrable_sq hf.integrable_sq,
    integral_const_mul]

variable [IsProbabilityMeasure P]

theorem forecast_loss (mt : Measurable T) (hf : MemLp f 2 P) (mb : Measurable b)
    (hb : MemLp (fun x => b (T x)) 2 P) :
    (∫ x, (b (T x)-f x)^2 ∂P) = (∫ x, f x^2 ∂P) - (∫ x, fitted P T f x^2 ∂P) +
      (∫ x, (b (T x)-fitted P T f x)^2 ∂P) := by
  rw [forecast_mse hf hb,forecast_mse (fitted_lp T hf) hb,forecast_test mt hf mb hb]
  ring

theorem forecast_lower (mt : Measurable T) (hf : MemLp f 2 P) (mb : Measurable b)
    (hb : MemLp (fun x => b (T x)) 2 P) :
    (∫ x, f x^2 ∂P)-(∫ x, fitted P T f x^2 ∂P) ≤ ∫ x, (b (T x)-f x)^2 ∂P := by
  rw [forecast_loss mt hf mb hb]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

theorem fitted_add_scale (T : X → Y) (hf : MemLp f 2 P) (hg : MemLp g 2 P) (a : ℝ) :
    fitted P T (fun x => f x+a*g x) =ᵐ[P] fun x => fitted P T f x+a*fitted P T g x := by
  have h₁ := condExp_add (m := MeasurableSpace.comap T (inferInstance : MeasurableSpace Y)) (hf.integrable (by norm_num))
    ((hg.integrable (by norm_num)).const_mul a)
  have h₂ := condExp_smul (μ := P) a g (MeasurableSpace.comap T (inferInstance : MeasurableSpace Y))
  filter_upwards [(forecast_view P T (fun x => f x+a*g x)).2,(forecast_view P T f).2,
    (forecast_view P T g).2,h₁,h₂] with x hx hy hz h1 h2
  exact hx.trans (h1.trans (congrArg₂ (fun u v : ℝ => u+v) hy.symm
    (h2.trans (congrArg (fun v => a*v) hz.symm))))

end
end V8.RealModel
