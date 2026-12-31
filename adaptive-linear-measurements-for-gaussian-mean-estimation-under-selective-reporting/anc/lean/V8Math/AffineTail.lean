import V8Math.TailParts

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem affine_standard_law (u b : ℝ) {v : NNReal} (hb : b^2 = (v:ℝ)) :
    MeasurePreserving (fun x => u+b*x) standardG (gaussianReal u v) := by
  have hh : MeasurePreserving (fun x => b*x) standardG (gaussianReal 0 v) := by
    refine ⟨by fun_prop,?_⟩
    unfold standardG
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    exact congrArg (gaussianReal 0) (NNReal.eq hb)
  have ht : MeasurePreserving (fun x => u+x) (gaussianReal 0 v) (gaussianReal u v) :=
    ⟨by fun_prop,by rw [gaussianReal_map_const_add,zero_add]⟩
  exact ht.comp hh

theorem affine_tail_moments {u b t : ℝ} {P : Measure ℝ} {S : Set ℝ}
    (hp : MeasurePreserving (fun x => u+b*x) standardG P)
    (hs : MeasurableSet S) (he : (fun x => u+b*x) ⁻¹' S = Ioi t) :
    P.real S = Q t ∧
    (∫ x in S, x ∂P) = u*Q t + b*phi t ∧
    (∫ x in S, x^2 ∂P) = (u^2+b^2)*Q t + (2*u*b+b^2*t)*phi t := by
  have hm : standardG.real (Ioi t) = Q t := by rw [real_tail,sub_zero]
  have hi := (standardG_memLp.integrable (by norm_num)).integrableOn (s := Ioi t)
  have hj := standardG_memLp.integrable_sq.integrableOn (s := Ioi t)
  refine ⟨?_,?_,?_⟩
  · rw [Measure.real_def,← hp.measure_preimage hs.nullMeasurableSet,he]
    exact hm
  · rw [← hp.map_eq,setIntegral_map hs measurable_id'.aestronglyMeasurable hp.aemeasurable,
      he,integral_add (integrable_const _) (hi.const_mul _),setIntegral_const,
      smul_eq_mul,hm,integral_const_mul,standard_upper_first]
    ring
  · have me : Measurable (fun x : ℝ => x^2) := by fun_prop
    rw [← hp.map_eq,setIntegral_map hs me.aestronglyMeasurable hp.aemeasurable,he]
    simp_rw [show ∀ x : ℝ, (u+b*x)^2 = u^2 + 2*u*b*x + b^2*x^2 by intro x;ring]
    have hk : IntegrableOn (fun x => u^2 + 2*u*b*x) (Ioi t) standardG :=
      (integrable_const _).add (hi.const_mul _)
    rw [integral_add hk (hj.const_mul _),
      integral_add (integrable_const _) (hi.const_mul _),setIntegral_const,smul_eq_mul,hm,
      integral_const_mul,standard_upper_first,integral_const_mul,standard_upper_second]
    ring

end
end V8.RealModel
