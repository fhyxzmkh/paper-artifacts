import V8Math.GroupParity
import V8Math.PilotRemainder

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {a ε : ℝ}

theorem groupWeight_lp (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) :
    MemLp (groupWeight a ε) 2 groupG := by
  rw [funext (groupWeight_expand a ε)]
  exact (((memLp_const 1).add ((edge_linear a).cycleLp.const_mul ε)).add
    ((edge_quadratic a).cycleLp.const_mul (ε^2))).add ((groupRest_lp ha he).const_mul (ε^3))

theorem groupWeight_test (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) {f : Group3 → ℝ}
    (hf : MemLp f 2 groupG) :
    (∫ p, f p*groupWeight a ε p ∂groupG) =
    (∫ p, f p ∂groupG)+ε*(∫ p, f p*groupLinear a p ∂groupG)+
    ε^2*(∫ p, f p*groupQuad a p ∂groupG)+ε^3*(∫ p, f p*groupRest a ε p ∂groupG) := by
  have hi : Integrable (fun p => f p*groupLinear a p) groupG :=
    hf.integrable_mul (edge_linear a).cycleLp
  have hj : Integrable (fun p => f p*groupQuad a p) groupG :=
    hf.integrable_mul (edge_quadratic a).cycleLp
  have hk : Integrable (fun p => f p*groupRest a ε p) groupG :=
    hf.integrable_mul (groupRest_lp ha he)
  have hl : Integrable (fun p => f p+ε*(f p*groupLinear a p)) groupG :=
    (hf.integrable (by norm_num)).add (hi.const_mul _)
  have hm : Integrable (fun p => f p+ε*(f p*groupLinear a p)+ε^2*(f p*groupQuad a p)) groupG :=
    hl.add (hj.const_mul _)
  have hv (p : Group3) : f p*groupWeight a ε p =
      f p+ε*(f p*groupLinear a p)+ε^2*(f p*groupQuad a p)+ε^3*(f p*groupRest a ε p) := by
    rw [groupWeight_expand];ring
  simp_rw [hv]
  rw [integral_add hm (hk.const_mul _),integral_add hl (hj.const_mul _),
    integral_add (hf.integrable (by norm_num)) (hi.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul]

theorem groupWeight_mean (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) :
    (∫ p, groupWeight a ε p ∂groupG) = 1 := by
  have hl : (∫ p, groupLinear a p ∂groupG) = 0 := (edge_linear a).cycleMean
  have hq : (∫ p, groupQuad a p ∂groupG) = 0 := (edge_quadratic a).cycleMean
  simpa only [one_mul,hl,hq,groupRest_mean ha he,integral_const,probReal_univ,one_smul,
    mul_zero,add_zero] using groupWeight_test ha he (memLp_const (1:ℝ))

def signA (a ε : ℝ) := (∫ p, groupT p*groupWeight a ε p ∂groupG)/ε
def signB (a ε : ℝ) := ∫ p, groupT p^2*groupWeight a ε p ∂groupG

theorem signA_exact (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) (hp : 0 < ε) :
    signA a ε + capInfo = ε^2 * ∫ p, groupT p*groupRest a ε p ∂groupG := by
  rw [signA,groupWeight_test ha he groupT_lp.second,groupT_mean,groupT_linear,groupT_quad]
  field_simp
  ring

theorem signB_exact (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) :
    signB a ε - capInfo = ε^2 * ((∫ p, centerT p*groupQuad a p ∂groupG) +
      ε*(∫ p, centerT p*groupRest a ε p ∂groupG)) := by
  have hi : Integrable (fun p => groupT p^2*groupWeight a ε p) groupG :=
    groupT_lp.square.integrable_mul (groupWeight_lp ha he)
  have hj := (groupWeight_lp ha he).integrable (by norm_num)
  have heq : (∫ p, centerT p*groupWeight a ε p ∂groupG) = signB a ε-capInfo := by
    simp_rw [centerT,sub_mul]
    rw [integral_sub hi (hj.const_mul _),integral_const_mul,groupWeight_mean ha he,mul_one,signB]
  rw [← heq,groupWeight_test ha he centerT_lp,centerT_mean,centerT_linear]
  ring

end
end V8.RealModel
