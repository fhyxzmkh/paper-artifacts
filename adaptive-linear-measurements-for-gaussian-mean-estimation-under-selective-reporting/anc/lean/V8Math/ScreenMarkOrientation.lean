import V8Math.ScreenCorrectionLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

theorem cdf_eq_strict_event {P : Measure ℝ} (hP : FullCDF P) (t : ℝ) :
    cdf P t = P.real (Iio t) := by
  let h := Ranks.inverse_law hP
  have hPre : Ranks.inverse P ⁻¹' Iio t =ᵐ[uniformCoin] Iio (cdf P t) := by
    filter_upwards [Ranks.coin_interior] with u hu
    change Ranks.inverse P u < t ↔ u < cdf P t
    rw [← hP.strict.lt_iff_lt,Ranks.inverse_eq hP hu]
  calc
    _ = uniformCoin.real (Iio (cdf P t)) := (Ranks.coin_prob (Ioo_subset_Icc_self (hP.inside t))).symm
    _ = (Measure.map (Ranks.inverse P) uniformCoin).real (Iio t) := by
      rw [measureReal_def,measureReal_def,Measure.map_apply h.measurable measurableSet_Iio,measure_congr hPre]
    _ = _ := congrArg (fun μ => μ.real (Iio t)) h.map_eq

def correctionAcceptance (n : ℕ) (α t : ℝ) : Set (Reports n × ℝ) :=
  {z | z.2 < ScreenReadPlan.screenGate (n+1) α (Ranks.below z.1 t)}

theorem correctionAcceptance_meas (n : ℕ) (α t : ℝ) :
    MeasurableSet (correctionAcceptance n α t) := by
  exact measurableSet_lt measurable_snd ((measurable_of_countable (ScreenReadPlan.screenGate (n+1) α)).comp
    (Ranks.below_meas measurable_fst measurable_const))

theorem correctionAcceptance_probability {P : Measure ℝ} [IsProbabilityMeasure P]
    (n : ℕ) {α : ℝ} (hα : α ∈ Icc 0 1) (t : ℝ) :
    ((copies P n).prod uniformCoin).real (correctionAcceptance n α t) =
      ∫ y : Reports n, ScreenReadPlan.screenGate (n+1) α (Ranks.below y t) ∂copies P n := by
  let E := correctionAcceptance n α t
  have hE : MeasurableSet E := correctionAcceptance_meas n α t
  let a : Reports n × ℝ → ℝ := E.indicator (fun _ => 1)
  have hI : Integrable a ((copies P n).prod uniformCoin) :=
    (integrable_const _).indicator hE
  have hEq : (∫ z, a z ∂(copies P n).prod uniformCoin) = ((copies P n).prod uniformCoin).real E := by
    rw [show a = E.indicator (fun _ => (1:ℝ)) from rfl,integral_indicator hE,setIntegral_const,smul_eq_mul,mul_one]
  rw [← hEq,integral_prod _ hI]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  let s := ScreenReadPlan.screenGate (n+1) α (Ranks.below y t)
  have he (u : ℝ) : a (y,u) = (Iio s).indicator (fun _ => 1) u := rfl
  simp_rw [he]
  rw [integral_indicator measurableSet_Iio,setIntegral_const,smul_eq_mul,mul_one,
    ScreenReadPlan.screenGate_probability hα]

theorem keep_orientation_probability {P : Measure ℝ} (hP : FullCDF P)
    (n : ℕ) {α : ℝ} (hα : α ∈ Icc 0 1) (t : ℝ) :
    (P.prod ((copies P n).prod uniformCoin)).real (Iio t ×ˢ correctionAcceptance n α t) =
      screenRetention (n+1) α (cdf P t) := by
  let _ := hP.prob
  rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,← measureReal_def,← measureReal_def,
    ← cdf_eq_strict_event hP,correctionAcceptance_probability n hα]
  exact screen_gate_and_partner hP n α t hα.1

end ScreenGrid
end
end V8.RealModel