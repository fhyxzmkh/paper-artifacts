import V8Math.SteinSample

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {w : Option I → ℝ}

theorem mill_row_mass (hw : rowRead w w = 1) :
    (∑ i, w (some i)^2) ≤ 1 := by
  rw [rowRead,Fintype.sum_option] at hw
  simp_rw [sq]
  linarith only [hw,sq_nonneg (w none)]

def millWeights (w : Option I → ℝ) (i : I) := millAxis0 I 0.1 (some i) * w (some i)

theorem millAxis0_sample_sq (I : Type) [Fintype I] (i : I) :
    millAxis0 I 0.1 (some i)^2 = 1/(Fintype.card I+100) := by
  change ((√(1+Fintype.card I*(0.1:ℝ)^2))⁻¹ * (-0.1))^2 = _
  rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem millAxis0_aux_sq (I : Type) [Fintype I] :
    millAxis0 I 0.1 none^2 = 100/(Fintype.card I+100) := by
  change ((√(1+Fintype.card I*(0.1:ℝ)^2))⁻¹ * 1)^2 = _
  rw [mul_one,inv_pow,Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem millWeights_sq (hw : rowRead w w = 1) :
    (∑ i, millWeights w i^2) ≤ 1/(Fintype.card I+100) := by
  simp_rw [millWeights,mul_pow,millAxis0_sample_sq,← Finset.mul_sum]
  exact mul_le_of_le_one_right (by positivity) (mill_row_mass hw)

theorem millWeights_total (hs : rowRead w (millAxis0 I 0.1) = 0) :
    (∑ i, millWeights w i)^2 = (100/(Fintype.card I+100))*w none^2 := by
  rw [rowRead_symm,rowRead,Fintype.sum_option] at hs
  have hh : (∑ i, millWeights w i) = -(millAxis0 I 0.1 none*w none) := by
    unfold millWeights;linarith only [hs]
  rw [hh,neg_sq,mul_pow,millAxis0_aux_sq]

theorem millWeights_row {d : ℝ} (hd : d ∈ Ioc (0:ℝ) 0.021)
    (hw : rowRead w w = 1) (hs : rowRead w (millAxis0 I 0.1) = 0) (b : Bool) :
    (∑ i, millWeights w i^2)*(1.025*0.012)^2 +
        ((∑ i, millWeights w i)*(-((rampSign b*millBeta d)^2)))^2 ≤
    ((1.025*0.012)^2 + 100*millUnit^4*w none^2)/(Fintype.card I+100) := by
  have ht : |rampSign b*millBeta d| ≤ millUnit := by
    rw [abs_mul,rampSign_abs,abs_of_nonneg (rampBeta_nonneg hd.1)]
    exact (mill_shift_range hd (by norm_num : (0:ℝ) < 0.012)).2.2
  have hu : (rampSign b*millBeta d)^4 ≤ millUnit^4 := by
    have he := pow_le_pow_left₀ (abs_nonneg _) ht 4
    rw [show 4 = 2*2 by rfl,pow_mul,sq_abs,← pow_mul] at he
    exact he
  rw [mul_pow (∑ i, millWeights w i),millWeights_total hs,neg_sq,← pow_mul]
  have h₁ := mul_le_mul_of_nonneg_right (millWeights_sq hw) (sq_nonneg (1.025*0.012))
  have h₂ := mul_le_mul_of_nonneg_left hu (show 0 ≤ (100/(Fintype.card I+100))*w none^2 by positivity)
  apply (add_le_add h₁ h₂).trans
  exact le_of_eq (by ring)

end
end V8.RealModel
