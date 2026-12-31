import V8Math.CenterPayoff
import V8Math.IndependentPowers
import V8Math.SignKL

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

structure CenterAlt (P : Measure ℝ) (u η : ℝ) : Prop where
  lp : MemLp (fun y => y) 2 P
  mean : (∫ y, y ∂P) = 0
  second : (∫ y, y^2 ∂P) = 1-u^2
  entropy : klDiv P standardG ≤ ENNReal.ofReal η

theorem sign_alt {t : ℝ} (ht : |t| ≤ 1/2) :
    CenterAlt (signSignal t) (t*capBiasUnit) (signEntropy t) := by
  have hu : |t| ≤ 1 := ht.trans (by norm_num)
  exact ⟨signSignal_lp hu,signSignal_mean hu,signSignal_second hu,(sign_KL ht).1.le⟩

variable {I : Type} [Fintype I] {P : Measure ℝ} {u η : ℝ}

theorem CenterAlt.neg (h : CenterAlt P u η) : CenterAlt P (-u) η :=
  ⟨h.lp,h.mean,by rw [neg_sq,h.second],h.entropy⟩

def centerAxis (r : Option I → ℝ) (p : (I → ℝ) × ℝ) := rowRead r (appendReal p.1 p.2)

theorem centerAxis_eq (r : Option I → ℝ) (p : (I → ℝ) × ℝ) :
    centerAxis r p = rowRead (fun i => r (some i)) p.1+r none*p.2 := by
  rw [centerAxis,rowRead,Fintype.sum_option,add_comm]
  rfl

variable [IsProbabilityMeasure P]

theorem CenterAlt.axis_lp (h : CenterAlt P u η) (r : Option I → ℝ) :
    MemLp (centerAxis r) 2 (centerInput I P) := by
  have hi : MemLp (rowRead (fun i => r (some i))) 2 (repetitions I P) := rowRead_lp h.lp _
  rw [funext (centerAxis_eq r)]
  exact (hi.comp_measurePreserving measurePreserving_fst).add
    ((standardG_memLp.const_mul _).comp_measurePreserving measurePreserving_snd)

theorem CenterAlt.axis_mean (h : CenterAlt P u η) (r : Option I → ℝ) :
    (∫ p, centerAxis r p ∂centerInput I P) = 0 := by
  have hi : MemLp (rowRead (fun i => r (some i))) 2 (repetitions I P) := rowRead_lp h.lp _
  have hj : MemLp (fun x => r none*x) 2 standardG := standardG_memLp.const_mul _
  have hi' : Integrable (fun p => rowRead (fun i => r (some i)) p.1) (centerInput I P) :=
    measurePreserving_fst.integrable_comp_of_integrable (hi.integrable (by norm_num))
  have hj' : Integrable (fun p => r none*p.2) (centerInput I P) :=
    measurePreserving_snd.integrable_comp_of_integrable (hj.integrable (by norm_num))
  simp_rw [centerAxis_eq]
  rw [integral_add hi' hj',integral_fun_fst (rowRead _),integral_fun_snd (fun x => r none*x),
    integral_const_mul,integral_id_gaussianReal,mul_zero,smul_zero,add_zero,probReal_univ,one_smul]
  rw [repetitions,rowRead_expectation h.lp,h.mean,mul_zero]

theorem CenterAlt.axis_second (h : CenterAlt P u η) (r : Option I → ℝ)
    (hr : rowRead r r = 1) :
    (∫ p, centerAxis r p^2 ∂centerInput I P) = 1-(1-r none^2)*u^2 := by
  have hi : MemLp (rowRead (fun i => r (some i))) 2 (repetitions I P) := rowRead_lp h.lp _
  have hj : MemLp (fun x => r none*x) 2 standardG := standardG_memLp.const_mul _
  have hz : (∫ x, r none*x ∂standardG) = 0 := by
    rw [integral_const_mul,integral_id_gaussianReal,mul_zero]
  have he : ∑ i, r (some i)^2 = 1-r none^2 := by
    rw [rowRead,Fintype.sum_option] at hr
    simp only [sq]
    linarith
  simp_rw [centerAxis_eq]
  rw [independent_square hi hj hz,repetitions,rowRead_second h.lp h.mean,h.second,he]
  simp_rw [mul_pow,integral_const_mul,standardG_second]
  ring

end
end V8.RealModel
