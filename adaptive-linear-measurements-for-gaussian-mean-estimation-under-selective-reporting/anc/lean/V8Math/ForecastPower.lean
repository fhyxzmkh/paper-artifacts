import V8Math.JointEntropy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} [IsProbabilityMeasure P] {f g : X → ℝ} {T : X → Y}

theorem forecastPower_add (mt : Measurable T) (hf : MemLp f 2 P) (hg : MemLp g 2 P) (v : ℝ) :
    forecastPower P T (fun x => f x+v*g x) =
    forecastPower P T f + v^2*forecastPower P T g+2*v*(∫ x, fitted P T f x*g x ∂P) := by
  have he : (fun x => fitted P T (fun y => f y+v*g y) x^2) =ᵐ[P]
      fun x => (fitted P T f x+v*fitted P T g x)^2 := (fitted_add_scale T hf hg v).pow_const 2
  have hv : MemLp (fun x => v*fitted P T g x) 2 P := (fitted_lp T hg).const_mul v
  have h (x) : fitted P T f x*(v*fitted P T g x) = v*(fitted P T f x*fitted P T g x) := by ring
  have ht : (∫ x, fitted P T f x*g x ∂P) = ∫ x, fitted P T f x*fitted P T g x ∂P :=
    forecast_test mt hg (forecast_meas _ _ _) (fitted_lp T hf)
  unfold forecastPower
  rw [integral_congr_ae he,mean_sq_sum (fitted_lp T hf) hv]
  simp_rw [mul_pow,h]
  rw [integral_const_mul,integral_const_mul,ht]
  ring

theorem forecastPower_cs (T : X → Y) (hf : MemLp f 2 P) (hg : MemLp g 2 P) (v : ℝ) :
    forecastPower P T (fun x => f x+v*g x) ≤
      (1+v^2)*(forecastPower P T f+forecastPower P T g) := by
  have he : (fun x => fitted P T (fun y => f y+v*g y) x^2) =ᵐ[P]
      fun x => (fitted P T f x+v*fitted P T g x)^2 := (fitted_add_scale T hf hg v).pow_const 2
  have ha := (fitted_lp T hf).integrable_sq
  have hb := (fitted_lp T hg).integrable_sq
  have hi : Integrable (fun x => (1+v^2)*(fitted P T f x^2+fitted P T g x^2)) P :=
    (ha.add hb).const_mul _
  have hh : Integrable (fun x => (fitted P T f x+v*fitted P T g x)^2) P :=
    ((fitted_lp T hf).add ((fitted_lp T hg).const_mul _)).integrable_sq
  unfold forecastPower
  rw [integral_congr_ae he,← integral_add ha hb,← integral_const_mul]
  exact integral_mono hh hi (fun x => by
    dsimp only
    linarith only [sq_nonneg (v*fitted P T f x-fitted P T g x)])

end
end V8.RealModel
