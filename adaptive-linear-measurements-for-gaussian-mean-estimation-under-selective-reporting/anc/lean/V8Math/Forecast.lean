import V8Math.ConditionalView
import V8Math.CenterTests
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {X Y : Type} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    {T : X → Y} {P : Measure X} {f : X → ℝ} {g : Y → ℝ}

def forecast (P : Measure X) (T : X → Y) (f : X → ℝ) :=
  Classical.choose (conditionalView_exists T P f)

def fitted (P : Measure X) (T : X → Y) (f : X → ℝ) (x : X) := forecast P T f (T x)

theorem forecast_view (P : Measure X) (T : X → Y) (f : X → ℝ) :
    ConditionalView T P f (forecast P T f) :=
  Classical.choose_spec (conditionalView_exists T P f)

theorem forecast_meas (P : Measure X) (T : X → Y) (f : X → ℝ) :
    Measurable (forecast P T f) := (forecast_view P T f).1

theorem fitted_meas (P : Measure X) (mt : Measurable T) (f : X → ℝ) :
    Measurable (fitted P T f) := (forecast_meas P T f).comp mt

theorem fitted_lp (T : X → Y) (hf : MemLp f 2 P) : MemLp (fitted P T f) 2 P :=
  (hf.condExp (by norm_num : (1:ENNReal) ≤ 2)).ae_eq (forecast_view P T f).2.symm

variable [IsProbabilityMeasure P]

theorem forecast_test (mt : Measurable T) (hf : MemLp f 2 P) (mg : Measurable g)
    (hg : MemLp (fun x => g (T x)) 2 P) :
    (∫ x, g (T x)*f x ∂P) = ∫ x, g (T x)*fitted P T f x ∂P := by
  have hm : Measurable[mY.comap T] T := Measurable.of_comap_le le_rfl
  have he := condExp_mul_of_stronglyMeasurable_left (mg.comp hm).stronglyMeasurable
    (hg.integrable_mul hf) (hf.integrable (by norm_num))
  have hi := integral_condExp (μ := P) (f := (fun x => g (T x))*f) mt.comap_le
  refine hi.symm.trans (integral_congr_ae ?_)
  filter_upwards [he,(forecast_view P T f).2] with x hx hx'
  exact hx.trans (congrArg (fun v => g (T x)*v) hx'.symm)

theorem forecast_square (mt : Measurable T) (hf : MemLp f 2 P) :
    (∫ x, fitted P T f x*f x ∂P) = ∫ x, fitted P T f x^2 ∂P := by
  simp_rw [sq]
  exact forecast_test mt hf (forecast_meas _ _ _) (fitted_lp T hf)

theorem forecast_pay (mt : Measurable T) (hf : MemLp f 2 P) :
    (∫ x, dualPay (f x) (fitted P T f x) ∂P) =
      (∫ x, fitted P T f x^2 ∂P)/2 := by
  have hg := fitted_lp T hf
  have hi : Integrable (fun x => fitted P T f x*f x) P := hg.integrable_mul hf
  unfold dualPay
  rw [integral_sub hi (hg.integrable_sq.div_const _),integral_div,forecast_square mt hf]
  ring

end
end V8.RealModel
