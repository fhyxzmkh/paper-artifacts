import V8Math.SwitchCross
import V8Math.GroupMoments

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem groupFull_lp : FourthLp groupFull groupG := by
  have hi := (capScore_fourLp 2).comp (measurePreserving_fst (ν := planeG))
  have hj := (capScore_fourLp 2).comp
    ((measurePreserving_fst (ν := standardG)).comp
      (measurePreserving_snd (μ := standardG) (ν := planeG)))
  exact (hi.add hj).add ((capScore_fourLp 2).comp groupRight_preserving)

theorem groupSum_lp : FourthLp groupSum groupG := by
  have hi := std_fourLp.comp (measurePreserving_fst (ν := planeG))
  have hj := std_fourLp.comp
    ((measurePreserving_fst (ν := standardG)).comp
      (measurePreserving_snd (μ := standardG) (ν := planeG)))
  exact (hi.add hj).add (std_fourLp.comp groupRight_preserving)

theorem groupT_residual :
    (∫ p, (groupFull p - groupT p)*groupT p ∂groupG) = 0 := by
  have hm : Measurable groupFull := by
    have h := (capScore_continuous 2).measurable
    unfold groupFull
    fun_prop
  have hi : Integrable (fun p => (groupFull p-groupT p)*groupT p) groupG :=
    (groupFull_lp.second.sub groupT_lp.second).integrable_mul groupT_lp.second
  have hj : Integrable (fun p : Group3 =>
      (capH p.1 p.2.1+capScore 2 p.2.2-switchT p.1 p.2)*switchT p.1 p.2) groupG := by
    simpa only [Function.comp_def,groupFull_rotate,groupT_rotate] using
      turnPair_preserving.integrable_comp_of_integrable hi
  rw [preserved_integral (f := fun p => (groupFull p-groupT p)*groupT p)
    turnPair_preserving ((hm.sub groupT_meas).mul groupT_meas)]
  simp_rw [groupFull_rotate,groupT_rotate]
  rw [integral_prod _ hj]
  simp_rw [switchT_residual,integral_zero]

theorem groupT_full : (∫ p, groupT p * groupFull p ∂groupG) = capInfo := by
  have h := groupT_residual
  have he (p : Group3) : (groupFull p - groupT p)*groupT p = groupT p*groupFull p-groupT p^2 :=
    by ring
  have hi : Integrable (fun p => groupT p*groupFull p) groupG :=
    groupT_lp.second.integrable_mul groupFull_lp.second
  simp_rw [he] at h
  rw [integral_sub hi groupT_lp.second.integrable_sq,groupT_second] at h
  exact sub_eq_zero.mp h

theorem groupT_sum : (∫ p, groupT p * groupSum p ∂groupG) = 0 := by
  have hm : Measurable groupSum := by unfold groupSum; fun_prop
  have h1 : Integrable (fun p : Group3 => p.1*switchT p.1 p.2) groupG :=
    (std_fourLp.comp (measurePreserving_fst (ν := planeG))).second.integrable_mul switchT_lp.second
  have h2 : Integrable (fun p : Group3 => p.2.2*switchT p.1 p.2) groupG :=
    (std_fourLp.comp groupRight_preserving).second.integrable_mul switchT_lp.second
  have he (p : Group3) : groupT (turnPair p)*groupSum (turnPair p) =
      (2/√2)*(p.1*switchT p.1 p.2)+p.2.2*switchT p.1 p.2 := by
    rw [groupT_rotate,groupSum_rotate]
    ring
  have hx (v : ℝ) : (∫ p, v*switchT v p ∂planeG) = v*capScore 4 v := by
    rw [integral_const_mul,switchT_first]
  rw [preserved_integral (f := fun p => groupT p * groupSum p)
    turnPair_preserving (groupT_meas.mul hm)]
  simp_rw [he]
  rw [integral_add (h1.const_mul _) h2,integral_const_mul,integral_prod _ h1,integral_prod _ h2]
  simp_rw [hx,switchT_spare,integral_zero,capScore_four_centered,mul_zero,add_zero]

end
end V8.RealModel
