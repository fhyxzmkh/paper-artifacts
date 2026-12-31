import V8Math.MillRule

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {X : Type} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {f : X → ℝ}

theorem millScore_lp (mf : Measurable f) (hf : MemLp f 2 P) :
    MemLp (fun x => millScore (f x)) 2 P :=
  (hf.const_mul _).sub (((millRamp_shape 0.038).uniform.comp f).two
    ((millRamp_meas _).comp mf))

theorem gainMean_lp (mf : Measurable f) (hf : MemLp f 2 P) :
    MemLp (fun x => gainMean (f x)) 2 P := by
  have hb : UniformBound oddGaussianTail := ⟨1,zero_le_one,oddGaussianTail_bound⟩
  have hl : MemLp (fun x => oddGaussianTail (f x)) 2 P :=
    (hb.comp f).two (oddGaussianTail_meas.comp mf)
  exact (hf.const_mul _).sub (hl.const_mul _)

theorem millRule_lp {Q : Measure Group3} [IsProbabilityMeasure Q] (t : ℝ)
    (h₁ : MemLp (fun x => x.1) 2 Q) (h₂ : MemLp (fun x => x.2.1) 2 Q)
    (h₃ : MemLp (fun x => x.2.2) 2 Q) : MemLp (millAt t) 2 Q := by
  classical
  let U := fun p => groupU (translateTriple (-t) p)
  have mu : Measurable U := by unfold U groupU translateTriple;fun_prop
  have hA : MemLp (fun x => x.1+ -t) 2 Q := h₁.add (memLp_const _)
  have hB : MemLp (fun x => x.2.1+ -t) 2 Q := h₂.add (memLp_const _)
  have hC : MemLp (fun x => x.2.2+ -t) 2 Q := h₃.add (memLp_const _)
  have hU : MemLp U 2 Q := by
    simp only [U,groupU,translateTriple,div_eq_mul_inv]
    exact (hA.add hB).mul_const _
  have hl := (millScore_lp (by fun_prop) hA).add (millScore_lp (by fun_prop) hB)
  have hr := (gainMean_lp mu hU).add (millScore_lp (by fun_prop) hC)
  exact MemLp.piecewise (mu millGate_meas).nullMeasurableSet (hl.restrict _) (hr.restrict _)

theorem millAt_lp {h : ℝ → ℝ} (hh : BandShape h) (t : ℝ) :
    MemLp (millAt t) 2 (gainLaw 0.012 h) := by
  let _ := hh.prob mill_band
  have hi := hh.lp mill_band
  apply millRule_lp
  · exact hi.comp_measurePreserving measurePreserving_fst
  · exact hi.comp_measurePreserving (measurePreserving_fst.comp measurePreserving_snd)
  · exact hi.comp_measurePreserving (measurePreserving_snd.comp measurePreserving_snd)

end
end V8.RealModel
