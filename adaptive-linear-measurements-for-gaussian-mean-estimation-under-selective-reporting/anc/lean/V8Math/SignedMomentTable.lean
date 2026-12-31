import V8Math.SignedMomentNumbers
import V8Math.SignedDesign
import V8Math.SignedMeanCoeff
import V8Math.SignedSecondCoeff

open Real Set MeasureTheory ProbabilityTheory
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace V8.RealModel
noncomputable section

private theorem signed_numeric_comparison {ε C c D PA PV I c₀ D₀ PA₀ PV₀ Il Iu Ir Cu M Mr δ : ℝ}
    (hε : ε ∈ Icc (0:ℝ) 0.015)
    (hC : C ∈ Icc (0:ℝ) Cu) (hc : c ∈ Icc (0:ℝ) c₀) (hD : D ∈ Icc (0:ℝ) D₀)
    (ha : PA ∈ Icc (0:ℝ) PA₀) (hv : PV ∈ Icc (0:ℝ) PV₀)
    (hI : I ∈ Icc Il Iu) (hInn : 0 ≤ I) (hIr : √I ≤ Ir) (hM : √M ≤ Mr) (hδ : 0 ≤ δ) :
    (-I+(2+ε+c*(√6+2*ε+ε^2))*√I*ε^2+
        (c^2*C+ε*capBiasUnit*(√3*(c*PV+D*PA)+c*D*PA))*δ ≤
      -Il+(2+0.015+c₀*(2.45+2*0.015+(0.015:ℝ)^2))*Ir*(0.015:ℝ)^2+
        (c₀^2*Cu+0.015*0.798*(1.733*(c₀*PV₀+D₀*PA₀)+c₀*D₀*PA₀))*δ) ∧
    (√I*(√M+√6*ε+2*ε^2+ε^3)+c*0.014 ≤
      Ir*(Mr+2.45*0.015+2*(0.015:ℝ)^2+(0.015:ℝ)^3)+c₀*0.014) ∧
    (I*(1+6*ε^2+4*ε^3+ε^4+2*c*ε*((1+ε)^4-1)+c^2*ε^2*(1+((1+ε)^4-1))) +
        ε*c^2*0.000134 + ε*capBiasUnit*(2*c^2*PV+2*c*D*PA+4*c^2)*δ ≤
      Iu*(1+6*(0.015:ℝ)^2+4*(0.015:ℝ)^3+(0.015:ℝ)^4+2*c₀*0.015*((1+0.015)^4-1)+
        c₀^2*(0.015:ℝ)^2*(1+((1+0.015)^4-1))) +
        0.015*c₀^2*0.000134 + 0.015*0.798*(2*c₀^2*PV₀+2*c₀*D₀*PA₀+4*c₀^2)*δ) := by
  have e0 := hε.1
  have he := hε.2
  have c0 := hc.1
  have c1 := hc.2
  have d0 := hD.1
  have d1 := hD.2
  have a0 := ha.1
  have a1 := ha.2
  have v0 := hv.1
  have v1 := hv.2
  have C0 := hC.1
  have C1 := hC.2
  have I0 := hI.1
  have I1 := hI.2
  have b0 := biasUnit_pos.le
  have b1 := signed_bias_numeric
  have r3 : √(3:ℝ) ≤ 1.733 := Real.sqrt_le_iff.mpr (by constructor <;> norm_num)
  have r6 : √(6:ℝ) ≤ 2.45 := Real.sqrt_le_iff.mpr (by constructor <;> norm_num)
  have J0 : 0 ≤ (1+ε)^4-1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have J1 : (1+ε)^4-1 ≤ (1+(0.015:ℝ))^4-1 :=
    sub_le_sub_right (pow_le_pow_left₀ (by linarith) (by linarith) 4) 1
  have cu0 := c0.trans c1
  have du0 := d0.trans d1
  have iu0 := hInn.trans I1
  have ir0 := (Real.sqrt_nonneg I).trans hIr
  constructor
  · gcongr
  constructor
  · gcongr
  · gcongr

theorem signed_two_moments_bounds {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h)
    (he : ε ∈ Ioc (0:ℝ) 0.015) (hβ : 0 ≤ shapeBias h) :
    let A := signedMeanCoeff signedContrast4 signedTotal2 2 0.497 ε h
    let V := signedSecondCoeff signedContrast4 signedTotal2 2 0.497 ε h
    let δ := 1-shapeBias h
    let ω := fun z => signedWeight 2 0.497 (rowRead signedContrast4 z)
    show Prop from -0.70 ≤ A ∧ A ≤ -0.1929+0.81*δ ∧ V ≤ 0.195+0.16*δ ∧
      |∫ z, ω z ∂SignedGroupLaw ε h| ≤ 0.014 ∧
        (∫ z, ω z^2 ∂SignedGroupLaw ε h) ≤ 0.21 := by
  intro A V δ ω
  have hp : (0.497:ℝ) ∈ Icc (0:ℝ) (1/2) := by constructor <;> norm_num
  have hp' : 0 < (0.497:ℝ) := by norm_num
  obtain ⟨ha,hv,hav⟩ := signed_adaptive_row_data
  obtain ⟨hPa,hPv,hsum⟩ := signed_absolute_two_rows
  have hac := signed_adaptive_active
  have hcard := signed_adaptive_active_card
  have hδ : 0 ≤ δ := sub_nonneg.mpr (abs_le.mp hh.bias_bound).2
  have hf := signed_weight_two_interval
  have hI0 : 0 ≤ signedWeightVariance 2 0.497 := by linarith only [hf.1]
  have hIr : √(signedWeightVariance 2 0.497) ≤ 0.441 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,hf.2.le.trans (by norm_num)⟩
  have hIm : signedWeightVariance 2 0.497 ≤ 0.19405 := hf.2.le
  have hMr : √(2:ℝ) ≤ 1.415 := Real.sqrt_le_iff.mpr (by constructor <;> norm_num)
  have η : ε ∈ Ioc (0:ℝ) 1 := ⟨he.1,he.2.trans (by norm_num)⟩
  have hmU := signed_mean_coeff_upper hh η signedContrast4 signedTotal2 hp hp' ha hv hav
    hac (by norm_num) hsum hβ
  have hmL := signed_mean_coeff_lower hh he signedContrast4 signedTotal2 hp ha hv hav hac hcard hIm
  have hV := signed_second_coeff_upper hh η signedContrast4 signedTotal2 (d := 2) hp hp' ha hv hav
  have hC : 1/((1-(0.497:ℝ)^2)*√(1-0.497^2))-1 ∈ Icc (0:ℝ) 0.532 := signed_firstInv_two_numeric
  have hC' : capBiasUnit*√(2:ℝ) ∈ Icc (0:ℝ) 1.13 :=
    ⟨mul_nonneg biasUnit_pos.le (Real.sqrt_nonneg _),signed_c_two_numeric⟩
  have hD : signedWeightSlope 2 0.497 ∈ Icc (0:ℝ) 0.962 := by
    refine ⟨?_,signed_slope_two_numeric⟩
    unfold signedWeightSlope
    have hb := biasUnit_pos
    positivity
  have hnum := signed_numeric_comparison (M := 2) ⟨he.1.le,he.2⟩ hC hC' hD
    ⟨Finset.sum_nonneg (fun _ _ => abs_nonneg _),hPa⟩
    ⟨Finset.sum_nonneg (fun _ _ => abs_nonneg _),hPv⟩ ⟨hf.1.le,hf.2.le⟩ hI0 hIr hMr hδ
  have hW := signed_group_weight_bounds
    (show (∑ i, signedContrast4 i^2) = 1 by simpa only [rowRead,sq] using ha)
    hp hIm hh ⟨he.1.le,he.2⟩
  refine ⟨?_,?_,?_,hW.1,hW.2.1⟩
  · apply le_trans _ hmL
    have hlo := hnum.2.1
    norm_num at hlo
    linarith only [hlo]
  · refine (hmU.trans hnum.1).trans ?_
    change -0.19404+(2+0.015+1.13*(2.45+2*0.015+(0.015:ℝ)^2))*0.441*(0.015:ℝ)^2 +
      (1.13^2*0.532+0.015*0.798*(1.733*(1.13*1.415+0.962*1.521)+1.13*0.962*1.521))*δ
      ≤ -0.1929+0.81*δ
    linarith only [hδ]
  · refine (hV.trans hnum.2.2).trans ?_
    linarith only [hδ]


theorem signed_four_moments_bounds {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h)
    (he : ε ∈ Ioc (0:ℝ) 0.015) (hβ : 0 ≤ shapeBias h) :
    let A := signedMeanCoeff signedFixedContrast4 signedTotal4 4 0.25 ε h
    let V := signedSecondCoeff signedFixedContrast4 signedTotal4 4 0.25 ε h
    let δ := 1-shapeBias h
    let ω := fun z => signedWeight 4 0.25 (rowRead signedFixedContrast4 z)
    show Prop from -0.64 ≤ A ∧ A ≤ -0.0826+0.41*δ ∧ V ≤ 0.084+0.31*δ ∧
      |∫ z, ω z ∂SignedGroupLaw ε h| ≤ 0.014 ∧
        (∫ z, ω z^2 ∂SignedGroupLaw ε h) ≤ 0.21 := by
  intro A V δ ω
  have hp : (0.25:ℝ) ∈ Icc (0:ℝ) (1/2) := by constructor <;> norm_num
  have hp' : 0 < (0.25:ℝ) := by norm_num
  obtain ⟨ha,hv,hav,_,hsum,hPA,hPV⟩ := signed_fixed_row_data
  have hPa := hPA.le
  have hPv := hPV.le
  have hac (i : Fin 4) : signedTotal4 i = 0 ∨ signedFixedContrast4 i^2 = 0.25 :=
    Or.inr (signed_fixed_active i)
  have hcard := signed_fixed_active_card
  have hδ : 0 ≤ δ := sub_nonneg.mpr (abs_le.mp hh.bias_bound).2
  have hf := signed_weight_four_interval
  have hI0 : 0 ≤ signedWeightVariance 4 0.25 := by linarith only [hf.1]
  have hIr : √(signedWeightVariance 4 0.25) ≤ 0.29 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,hf.2.le.trans (by norm_num)⟩
  have hIm : signedWeightVariance 4 0.25 ≤ 0.19405 := hf.2.le.trans (by norm_num)
  have hMr : √(4:ℝ) ≤ 2 := Real.sqrt_le_iff.mpr (by constructor <;> norm_num)
  have η : ε ∈ Ioc (0:ℝ) 1 := ⟨he.1,he.2.trans (by norm_num)⟩
  have hmU := signed_mean_coeff_upper hh η signedFixedContrast4 signedTotal4 hp hp' ha hv hav
    hac (by norm_num) hsum hβ
  have hmL := signed_mean_coeff_lower hh he signedFixedContrast4 signedTotal4 hp ha hv hav hac hcard hIm
  have hV := signed_second_coeff_upper hh η signedFixedContrast4 signedTotal4 (d := 4) hp hp' ha hv hav
  have hC : 1/((1-(0.25:ℝ)^2)*√(1-0.25^2))-1 ∈ Icc (0:ℝ) 0.103 := signed_firstInv_four_numeric
  have hC' : capBiasUnit*√(4:ℝ) ∈ Icc (0:ℝ) 1.596 :=
    ⟨mul_nonneg biasUnit_pos.le (Real.sqrt_nonneg _),signed_c_four_numeric⟩
  have hD : signedWeightSlope 4 0.25 ∈ Icc (0:ℝ) 0.647 := by
    refine ⟨?_,signed_slope_four_numeric⟩
    unfold signedWeightSlope
    have hb := biasUnit_pos
    positivity
  have hnum := signed_numeric_comparison (M := 4) ⟨he.1.le,he.2⟩ hC hC' hD
    ⟨Finset.sum_nonneg (fun _ _ => abs_nonneg _),hPa⟩
    ⟨Finset.sum_nonneg (fun _ _ => abs_nonneg _),hPv⟩ ⟨hf.1.le,hf.2.le⟩ hI0 hIr hMr hδ
  have hW := signed_group_weight_bounds
    (show (∑ i, signedFixedContrast4 i^2) = 1 by simpa only [rowRead,sq] using ha)
    hp hIm hh ⟨he.1.le,he.2⟩
  refine ⟨?_,?_,?_,hW.1,hW.2.1⟩
  · apply le_trans _ hmL
    have hlo := hnum.2.1
    norm_num at hlo
    linarith only [hlo]
  · refine (hmU.trans hnum.1).trans ?_
    change -0.08351+(2+0.015+1.596*(2.45+2*0.015+(0.015:ℝ)^2))*0.29*(0.015:ℝ)^2 +
      (1.596^2*0.103+0.015*0.798*(1.733*(1.596*2+0.647*2)+1.596*0.647*2))*δ
      ≤ -0.0826+0.41*δ
    linarith only [hδ]
  · refine (hV.trans hnum.2.2).trans ?_
    linarith only [hδ]

end
end V8.RealModel
