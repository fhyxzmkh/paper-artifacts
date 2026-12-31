import V8Math.JointDual
import V8Math.ForecastRisk

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

variable {X Y J : Type} [MeasurableSpace X] [MeasurableSpace Y] [Fintype J]
    {T : X → Y} {U : X → J → ℝ} {P Q : Measure X} {R : Measure Y} {η : ℝ}

def fairRead (T : X → Y) (p : Bool × X) := T p.2
def fairAxis (U : X → J → ℝ) (i : J) (p : Bool × X) := U p.2 i
def forecastPower (P : Measure X) (T : X → Y) (f : X → ℝ) := ∫ x, fitted P T f x^2 ∂P

theorem forecastPower_nonneg (P : Measure X) (T : X → Y) (f : X → ℝ) :
    0 ≤ forecastPower P T f := integral_nonneg fun _ => sq_nonneg _

theorem fairRead_meas (mt : Measurable T) : Measurable (fairRead T) := mt.comp measurable_snd

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem joint_entropy [IsProbabilityMeasure R]
    (hη : 0 ≤ η) (mt : Measurable T) (mu : Measurable U)
    (hp : klDiv (P.map (fun x => (T x,U x))) (R.prod (gaussianRows J)) ≤ ENNReal.ofReal η)
    (hq : klDiv (Q.map (fun x => (T x,U x))) (R.prod (gaussianRows J)) ≤ ENNReal.ofReal η)
    (hu : ∀ i, MemLp (fairAxis U i) 2 (fairLaw P Q)) :
    forecastPower (fairLaw P Q) (fairRead T) fairSign+
    (∑ i, forecastPower (fairLaw P Q) (fairRead T) (fairAxis U i)) ≤ 2*η := by
  let ν := fairLaw P Q
  let Z := fairRead T
  let g := forecast ν Z fairSign
  let a := fun i => forecast ν Z (fairAxis U i)
  let A := fun p => dualPay (fairSign p) (fitted ν Z fairSign p)
  let B := fun i p => dualPay (fairAxis U i p) (fitted ν Z (fairAxis U i) p)
  have hi : Integrable A ν := dualPay_int (fairSign_lp P Q) (fitted_lp Z (fairSign_lp P Q))
  have hj (i) : Integrable (B i) ν := dualPay_int (hu i) (fitted_lp Z (hu i))
  have hk : Integrable (fun p => ∑ i, B i p) ν := integrable_finsetSum _ (fun i _ => hj i)
  have hr : Integrable (jointReward T U g a) ν := hi.add hk
  have ht := joint_dual_test hη mt mu hp hq (forecast_meas _ _ _)
    (fun _ => forecast_meas _ _ _) hr
  change (∫ p, A p + ∑ i, B i p ∂ν) ≤ η at ht
  have h1 : (∫ p, A p ∂ν) = forecastPower ν Z fairSign/2 :=
    forecast_pay (fairRead_meas mt) (fairSign_lp P Q)
  have h2 (i) : (∫ p, B i p ∂ν) = forecastPower ν Z (fairAxis U i)/2 :=
    forecast_pay (fairRead_meas mt) (hu i)
  rw [integral_add hi hk,integral_finsetSum _ (fun i _ => hj i),h1] at ht
  simp_rw [h2,← Finset.sum_div] at ht
  change forecastPower ν Z fairSign+(∑ i, forecastPower ν Z (fairAxis U i)) ≤ 2*η
  linarith

end
end V8.RealModel
