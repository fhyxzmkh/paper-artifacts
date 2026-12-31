import V8Math.GainShiftLaw

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem gain_normal_shift (t : ℝ) :
    GainShiftLaw standardG (fun x => x+t) (fun x => x) (shiftLikelihood t) 1 t := by
  have hp : ProjectedDensity id standardG standardG (fun _ => 1) :=
    ⟨measurable_const,fun _ => zero_le_one,by simp⟩
  have hd : ProjectedDensity (fun x => x+t) standardG standardG (shiftLikelihood t) := by
    have he : tiltTranslate t (fun _ => 1) = shiftLikelihood t := by
      funext x;rw [tiltTranslate,mul_one]
    rw [← he];exact hp.translateReal t
  refine ⟨measurable_id'.add_const _,hd,standardG_memLp,shiftLikelihood_lp _,
    by rw [integral_id_gaussianReal],standardG_second,?_,?_⟩
  · simp_rw [sq,shiftLikelihood_kernel,one_mul]
  · rw [← hd.expect (measurable_id'.add_const _) measurable_id',
      integral_add std_fourLp.integrable (integrable_const _),integral_id_gaussianReal,
      integral_const,probReal_univ,one_smul,zero_add,one_mul]

theorem groupSum_mean : (∫ p, groupSum p ∂groupG) = 0 := by
  apply groupOdd_integral (show Measurable groupSum by unfold groupSum;fun_prop)
  intro p
  simp only [groupSum,Prod.fst_neg,Prod.snd_neg]
  ring

theorem groupSum_second : (∫ p, groupSum p^2 ∂groupG) = 3 := by
  have hm : Measurable groupSum := by unfold groupSum;fun_prop
  have hi : MemLp (fun p : ℝ × ℝ => p.1+p.2) 2 planeG := pairTest_lp standardG_memLp
  have hz : (∫ x, x ∂standardG) = 0 := by rw [integral_id_gaussianReal]
  rw [preserved_integral (measurePreserving_prodAssoc standardG standardG standardG)
    (hm.pow_const (2:ℕ))]
  change (∫ p, (p.1.1+p.1.2+p.2)^2 ∂planeG.prod standardG) = _
  rw [independent_square hi standardG_memLp hz,
    independent_square standardG_memLp standardG_memLp hz,standardG_second]
  norm_num

theorem gain_group_shift (t : ℝ) :
    GainShiftLaw groupG (translateTriple t) groupSum (fullWeight (shiftLikelihood t)) 3 t := by
  have h := gain_normal_shift t
  have m := h.meas
  have hd : ProjectedDensity (translateTriple t) groupG groupG (fullWeight (shiftLikelihood t)) :=
    h.density.prod (h.density.prod h.density m m) m (m.prodMap m)
  refine ⟨translateTriple_meas _,hd,groupSum_lp.second,external_lp h.like
    (external_lp h.like h.like),groupSum_mean,groupSum_second,?_,?_⟩
  · rw [← rms_sq,fullWeight,tripleOuter_rms,mul_pow,mul_pow,rms_sq,h.power,one_mul,
      ← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  · have hm : Measurable groupSum := by unfold groupSum;fun_prop
    have he (p) : groupSum (translateTriple t p) = groupSum p+3*t := by
      simp only [groupSum,translateTriple];ring
    rw [← hd.expect (translateTriple_meas _) hm]
    simp_rw [he]
    rw [integral_add groupSum_lp.integrable (integrable_const _),groupSum_mean,
      integral_const,probReal_univ,one_smul,zero_add]

end
end V8.RealModel
