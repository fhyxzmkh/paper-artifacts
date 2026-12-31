import V8Math.JointEntropy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {T : X → Y}
  {P Q : Measure X} {R : Measure Y} {η : ℝ} {H : X → ℝ}

def fairFeature (H : X → ℝ) (p : Bool × X) := H p.2

theorem fairFeature_lp (mh : Measurable H) (hp : MemLp H 2 P) (hq : MemLp H 2 Q) :
    MemLp (fairFeature H) 2 (fairLaw P Q) :=
  (fairLaw_lp (show Measurable (fairFeature H) from mh.comp measurable_snd)).mpr ⟨hp,hq⟩

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]

theorem sign_forecast_entropy (hη : 0 ≤ η) (mt : Measurable T)
    (hp : klDiv (P.map T) R ≤ ENNReal.ofReal η) (hq : klDiv (Q.map T) R ≤ ENNReal.ofReal η) :
    forecastPower (fairLaw P Q) (fairRead T) fairSign ≤ 2*η := by
  let ν := fairLaw P Q
  let Z := fairRead T
  let g := forecast ν Z fairSign
  have hs := fairSign_lp P Q
  have ml := fitted_meas ν (fairRead_meas mt) fairSign
  have hl := fitted_lp Z hs
  have hm : Measurable (fun p => dualPay (fairSign p) (fitted ν Z fairSign p)) := by
    have m : Measurable (fairSign (X := X)) := fairSign_meas
    unfold dualPay
    fun_prop
  obtain ⟨h1,h2⟩ := (fairLaw_lp ml).mp hl
  have hh : ((∫ x, dualPay 1 (g (T x)) ∂P)+(∫ x, dualPay (-1) (g (T x)) ∂Q))/2 ≤ η :=
    sign_dual_test hη mt hp hq (forecast_meas _ _ _) h1 h2
  have hu := (fairLaw_mean hm (dualPay_int hs hl)).trans_le hh
  rw [forecast_pay (fairRead_meas mt) hs] at hu
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp hu |>.trans_eq (mul_comm _ _)

theorem aux_forecast_entropy (hη : 0 ≤ η) (mt : Measurable T) (mh : Measurable H)
    (hp : klDiv (P.map (fun x => (T x,H x))) (R.prod standardG) ≤ ENNReal.ofReal η)
    (hq : klDiv (Q.map (fun x => (T x,H x))) (R.prod standardG) ≤ ENNReal.ofReal η)
    (hl : MemLp H 2 P) (hr : MemLp H 2 Q) :
    forecastPower (fairLaw P Q) (fairRead T) (fairFeature H) ≤ 2*η := by
  let ν := fairLaw P Q
  let Z := fairRead T
  let f := fairFeature H
  let g := forecast ν Z f
  have hs := fairFeature_lp mh hl hr
  have ml := fitted_meas ν (fairRead_meas mt) f
  have hx := fitted_lp Z hs
  have hm : Measurable (fun p => dualPay (f p) (fitted ν Z f p)) := by
    have m : Measurable f := mh.comp measurable_snd
    unfold dualPay
    fun_prop
  obtain ⟨h1,h2⟩ := (fairLaw_lp ml).mp hx
  have h3 : (∫ x, dualPay (H x) (g (T x)) ∂P) ≤ η :=
    gauss_dual_test hη mt mh hp (forecast_meas _ _ _) h1 hl
  have h4 : (∫ x, dualPay (H x) (g (T x)) ∂Q) ≤ η :=
    gauss_dual_test hη mt mh hq (forecast_meas _ _ _) h2 hr
  have hh := (fairLaw_mean hm (dualPay_int hs hx)).trans_le
    (div_le_div_of_nonneg_right (add_le_add h3 h4) (by norm_num : (0:ℝ) ≤ 2))
  rw [forecast_pay (fairRead_meas mt) hs] at hh
  unfold forecastPower
  linarith only [hh]

end
end V8.RealModel
