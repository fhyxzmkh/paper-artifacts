import V8Math.GroupExpansion
import V8Math.SignalScalar

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem groupG_neg : MeasurePreserving (fun p : Group3 => -p) groupG groupG :=
  standardG_neg_preserve.prod (standardG_neg_preserve.prod standardG_neg_preserve)

theorem groupOdd_integral {f : Group3 → ℝ} (mf : Measurable f) (hf : ∀ p, f (-p) = -f p) :
    (∫ p, f p ∂groupG) = 0 := by
  have he := preserved_integral groupG_neg mf
  simp_rw [hf,integral_neg] at he
  linarith

theorem groupU_neg (p : Group3) : groupU (-p) = -groupU p := by
  simp only [groupU,Prod.fst_neg,Prod.snd_neg]
  ring

theorem groupT_odd (p : Group3) : groupT (-p) = -groupT p := by
  simp only [groupT,groupU_neg,abs_neg,capScore_odd,Prod.fst_neg,Prod.snd_neg]
  split <;> ring

def centerT (p : Group3) := groupT p^2-capInfo

theorem centerT_meas : Measurable centerT := (groupT_meas.pow_const (2:ℕ)).sub_const _

theorem centerT_lp : MemLp centerT 2 groupG := groupT_lp.square.sub (memLp_const capInfo)

theorem centerT_even (p : Group3) : centerT (-p) = centerT p := by
  rw [centerT,centerT,groupT_odd,neg_sq]

theorem centerT_mean : (∫ p, centerT p ∂groupG) = 0 := by
  unfold centerT
  rw [integral_sub groupT_lp.second.integrable_sq (integrable_const _),
    groupT_second,integral_const,probReal_univ,one_smul,sub_self]

theorem groupT_linear (a : ℝ) :
    (∫ p, groupT p*groupLinear a p ∂groupG) = -capInfo := by
  have he (p : Group3) : groupT p*groupLinear a p =
      (pairC-a)*(groupT p*groupSum p) - groupT p*groupFull p := by
    rw [groupLinear_eq]
    ring
  have hi : Integrable (fun p => groupT p*groupSum p) groupG :=
    groupT_lp.second.integrable_mul groupSum_lp.second
  have hj : Integrable (fun p => groupT p*groupFull p) groupG :=
    groupT_lp.second.integrable_mul groupFull_lp.second
  simp_rw [he]
  rw [integral_sub (hi.const_mul _) hj,integral_const_mul,groupT_sum,groupT_full,mul_zero,zero_sub]

theorem groupT_quad (a : ℝ) : (∫ p, groupT p*groupQuad a p ∂groupG) = 0 := by
  apply groupOdd_integral (f := fun p => groupT p*groupQuad a p) (groupT_meas.mul (cycleSum_meas (edge_quadratic a).meas))
  intro p
  rw [groupT_odd,groupQuad_even,neg_mul]

theorem centerT_linear (a : ℝ) : (∫ p, centerT p*groupLinear a p ∂groupG) = 0 := by
  apply groupOdd_integral (f := fun p => centerT p*groupLinear a p) (centerT_meas.mul (cycleSum_meas (edge_linear a).meas))
  intro p
  rw [centerT_even,groupLinear_odd,mul_neg]

end
end V8.RealModel
