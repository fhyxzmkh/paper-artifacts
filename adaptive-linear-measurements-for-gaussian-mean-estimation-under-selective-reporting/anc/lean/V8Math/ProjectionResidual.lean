import V8Math.SignalDefect

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {B : κ → Option ι → ℝ}
  {L : (κ → ℝ) → ℝ} {t : ℝ}

variable {A : (κ → ℝ) → ℝ}

theorem reportTrace_nonneg (B : κ → Option ι → ℝ) : 0 ≤ reportTrace B :=
  Finset.sum_nonneg fun _ _ => leverage_nonneg B _

theorem defect_projection_eq (ho : OrthoRows B) (t : ℝ) (ha : IsProjectedScore B A)
    (hA : MemLp A 2 (gaussianRows κ)) :
    reportProjection ho ((defect_lp t).toLp _) = reportLinear ho t - t • hA.toLp A := by
  have hv : (defect_lp t).toLp _ =
      (signalExcess_lp t).toLp _ - t • rawSignScore_lp.toLp _ := by
    exact ((signalExcess_lp t).toLp_sub (rawSignScore_lp.const_smul t)).trans
      (congrArg (fun v => (signalExcess_lp t).toLp _ - v) (rawSignScore_lp.toLp_const_smul t))
  rw [hv,score_projection_eq ho ha hA]
  simp only [reportProjection,reportLinear,map_sub,map_smul,Finset.sum_sub_distrib,Finset.smul_sum]

theorem linear_defect_norm (ho : OrthoRows B)
    (hl : ∀ i, leverage B (some i) ≤ 1/2) (hr : reportTrace B ≤ 19)
    (ht : 0 < |t|) (he : |t| ≤ 0.01) (ha : IsProjectedScore B A)
    (hA : MemLp A 2 (gaussianRows κ)) :
    ‖reportLinear ho t - t • hA.toLp A‖ ≤ 2.45*t^2 := by
  rw [← defect_projection_eq ho t ha hA]
  have hc := defect_centered (t := t) (by linarith)
  have h := cap_linear_bound ho hl (defect_lp t) hc.1 hc.2
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 4))
    (defect_half_bound ht he) (integral_nonneg fun _ => sq_nonneg _) (by norm_num)
  apply le_of_sq_le_sq _ (by positivity)
  refine h.trans (h1.trans ?_)
  linarith only [show 0 ≤ t^4 by positivity]

theorem likelihood_residual (ho : OrthoRows B)
    (hl : ∀ i, leverage B (some i) ≤ 1/2) (hr : reportTrace B ≤ 19)
    (ht : 0 < |t|) (he : |t| ≤ 0.01) (hi : MemLp L 2 (gaussianRows κ))
    (hc : ConditionalView (projectRows B) (signInput ι 0) (inputLikelihood t) L)
    (ha : IsProjectedScore B A) (hA : MemLp A 2 (gaussianRows κ)) :
    (∫ z, (L z-1-t*A z)^2 ∂gaussianRows κ) ≤ 64*t^4 := by
  let F := fun z => L z-1
  have hf : MemLp F 2 (gaussianRows κ) := hi.sub (memLp_const 1)
  have hg : MemLp (fun z => F z-reportLinear ho t z) 2 (gaussianRows κ) :=
    hf.sub (Lp.memLp _)
  have h := liftTail_real ho hl hr ht he hi hc
  have h1 : ‖hf.toLp F-reportLinear ho t‖ ≤ 5.37*t^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    have heq : hg.toLp _ = hf.toLp F-reportLinear ho t := by
      exact (hf.toLp_sub (Lp.memLp _)).trans (by rw [Lp.toLp_coeFn])
    rw [← heq,← realLp_square hg]
    exact h
  have h2 := linear_defect_norm ho hl hr ht he ha hA
  have h3 : ‖hf.toLp F-t • hA.toLp A‖ ≤ 8*t^2 := by
    rw [← sub_add_sub_cancel (hf.toLp F) (reportLinear ho t) (t • hA.toLp A)]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (by nlinarith))
  have hp : MemLp (fun z => F z-t*A z) 2 (gaussianRows κ) := hf.sub (hA.const_mul t)
  have heq : hp.toLp _ = hf.toLp F-t • hA.toLp A :=
    (hf.toLp_sub (hA.const_smul t)).trans (congrArg (fun w => hf.toLp F-w) (hA.toLp_const_smul t))
  change (∫ z, (F z-t*A z)^2 ∂gaussianRows κ) ≤ _
  rw [realLp_square hp,heq]
  exact (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq (by ring)

end
end V8.RealModel
