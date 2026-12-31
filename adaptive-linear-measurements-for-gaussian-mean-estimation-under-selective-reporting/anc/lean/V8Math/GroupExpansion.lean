import V8Math.EdgeMoments

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {a ε : ℝ}

def groupWeight (a ε : ℝ) :=
  tripleOuter (upperPairWeight a ε) (upperPairWeight a ε) (upperPairWeight a ε)

theorem groupWeight_expand (a ε : ℝ) (p : Group3) :
    groupWeight a ε p =
      1+ε*groupLinear a p+ε^2*groupQuad a p+ε^3*groupRest a ε p := by
  simp only [groupWeight,groupRest,groupLead,groupPairs,groupTriple,groupLinear,groupQuad,
    cycleSum,edge,groupCycle,edgeLinear,edgeQuad,edgeThird,edgeLast,tripleOuter,pairOuter,pairF,pairD,
    upperPair_expand]
  ring

theorem groupLinear_eq (a : ℝ) (p : Group3) :
    groupLinear a p = -groupFull p+(pairC-a)*groupSum p := by
  simp only [groupLinear,cycleSum,edge,edgeLinear,groupCycle,pairA_formula,groupFull,groupSum]
  ring

theorem groupLinear_odd (a : ℝ) (p : Group3) : groupLinear a (-p) = -groupLinear a p := by
  simp only [groupLinear,cycleSum,edge,edgeLinear,groupCycle,Prod.fst_neg,Prod.snd_neg,pairA_odd]
  ring

theorem groupQuad_even (a : ℝ) (p : Group3) : groupQuad a (-p) = groupQuad a p := by
  simp only [groupQuad,cycleSum,edge,edgeQuad,groupCycle,Prod.fst_neg,Prod.snd_neg,pairOuter,
    pairB_even,pairA_odd,neg_mul_neg]

theorem groupQuad_energy (a : ℝ) :
    (∫ p, groupQuad a p^2 ∂groupG) = 3*pairY a + 3*(pairX a)^2 := by
  rw [groupQuad,(edge_quadratic a).cycleEnergy]
  unfold edgeQuad
  rw [outer_left_square (factor_B a) (factor_A a),pairX_eq,pairY_eq]
  ring

theorem pairE_second_bound (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) :
    rms standardG (pairE a ε)^2 ≤ 1.047*pairJGram a+1/10^12 := by
  rw [rms_sq];exact (pairE_control ha he).2

theorem groupLead_energy (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) :
    (∫ p, groupLead a ε p^2 ∂groupG) =
      3*rms standardG (pairE a ε)^2+6*pairX a*pairY a := by
  have ho := gaussian_odd_cross (factor_A a).meas (factor_B a).meas (pairA_odd a) (pairB_even a)
  rw [groupLead,(edge_third ha he).cycleEnergy]
  unfold edgeThird
  rw [outer_mixed_square (factor_E ha he) (factor_A a) (factor_B a) ho,pairX_eq,pairY_eq,rms_sq]
  ring

theorem groupRest_lp (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) :
    MemLp (groupRest a ε) 2 groupG := by
  have hf := factor_F ha he
  exact ((edge_third ha he).cycleLp.add (edge_last ha he).cycleLp).add (tripleOuter_lp hf hf hf)

theorem groupRest_mean (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) :
    (∫ p, groupRest a ε p ∂groupG) = 0 := by
  have hf := factor_F ha he
  have hi : Integrable (groupLead a ε) groupG := (edge_third ha he).cycleLp.integrable (by norm_num)
  have hj : Integrable (groupPairs a ε) groupG := (edge_last ha he).cycleLp.integrable (by norm_num)
  have hk : Integrable (groupTriple a ε) groupG := (tripleOuter_lp hf hf hf).integrable (by norm_num)
  have hl : Integrable (fun p => groupLead a ε p+groupPairs a ε p) groupG := hi.add hj
  unfold groupRest
  rw [integral_add hl hk,integral_add hi hj,groupLead,groupPairs,groupTriple,
    (edge_third ha he).cycleMean,(edge_last ha he).cycleMean,tripleOuter_mean hf,add_zero,add_zero]

end
end V8.RealModel
