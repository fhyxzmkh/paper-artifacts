import V8Math.SurvivorBound

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {B q M t : ℝ} {f : ℝ → ℝ}

theorem rangeWeight_one (B x : ℝ) : 1 ≤ rangeWeight B x :=
  le_add_of_nonneg_right (by positivity)

theorem Survives.sample_weight (h : Survives B q M t) (x : ℝ) :
    rangeWeight B (postSample M t x) ≤ 3+2*x^2 := by
  have hm : M^2 ≤ 1 := by nlinarith [h.small,abs_nonneg M,sq_abs M]
  have hs : (√(1-t)*x)^2 ≤ x^2 := by
    rw [mul_pow,Real.sq_sqrt (by linarith [h.upper])]
    exact mul_le_of_le_one_left (sq_nonneg _) (by linarith [h.lower])
  have hu : postSample M t x ^ 2 ≤ 2+2*x^2 := by
    unfold postSample
    nlinarith [sq_nonneg (M-√(1-t)*x)]
  refine (add_le_add_right (div_le_self (sq_nonneg _) (show 1 ≤ B^2 by nlinarith [h.base])) _).trans ?_
  linarith

theorem Survives.weight_int (h : Survives B q M t) :
    Integrable (fun x => rangeWeight B (postSample M t x)) standardG ∧
    (∫ x, rangeWeight B (postSample M t x) ∂standardG) ≤ 5 := by
  have hi : Integrable (fun x => 3+2*x^2) standardG :=
    (integrable_const _).add (standardG_memLp.integrable_sq.const_mul _)
  have hj : Integrable (fun x => rangeWeight B (postSample M t x)) standardG := by
    apply hi.mono' ((rangeWeight_meas B).comp (postSample_meas M t)).aestronglyMeasurable
    exact ae_of_all _ fun x => (Real.norm_of_nonneg (zero_le_one.trans
      (rangeWeight_one _ _))).trans_le (h.sample_weight x)
  refine ⟨hj,(integral_mono hj hi h.sample_weight).trans_eq ?_⟩
  rw [integral_add (integrable_const _) (standardG_memLp.integrable_sq.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,standardG_second]
  norm_num

def pastCost (B : ℝ) (f : ℝ → ℝ) (u : ℝ) := markWeight f u * rangeWeight B u

theorem pastCost_meas (B : ℝ) (mf : Measurable f) : Measurable (pastCost B f) :=
  (markWeight_meas mf).mul (rangeWeight_meas B)

theorem pastCost_dominates (B : ℝ) (f : ℝ → ℝ) (u : ℝ) : markWeight f u ≤ pastCost B f u :=
  le_mul_of_one_le_right (markWeight_nonneg _ _) (rangeWeight_one _ _)

/-- The scalar posterior estimate in (pastmoment). No boundedness hypothesis on the shift. -/
theorem Survives.past_moment (h : Survives B q M t)
    (mf : Measurable f) (hf : MemLp f 2 standardG) (hr : InRange B f) :
    Integrable (fun x => pastCost B f (postSample M t x)) standardG ∧
    (∫ x, pastCost B f (postSample M t x) ∂standardG) ≤
      15*Real.exp (q/4)*priorEnergy f := by
  obtain ⟨hi,he⟩ := h.energy_weight mf hf hr
  obtain ⟨hj,hj'⟩ := h.weight_int
  simp only [pastCost,markWeight,add_mul]
  refine ⟨hi.add (hj.const_mul _),?_⟩
  rw [integral_add hi (hj.const_mul _),integral_const_mul]
  have hp := priorEnergy_nonneg f
  have hh : 1 ≤ Real.exp (q/4) := Real.one_le_exp (by linarith [h.level])
  dsimp only at he
  linarith [mul_le_mul_of_nonneg_left hj' hp,mul_le_mul_of_nonneg_right hh hp]

theorem Survives.mark_moment (h : Survives B q M t)
    (mf : Measurable f) (hf : MemLp f 2 standardG) (hr : InRange B f) :
    Integrable (fun x => markWeight f (postSample M t x)) standardG ∧
    (∫ x, markWeight f (postSample M t x) ∂standardG) ≤
      15*Real.exp (q/4)*priorEnergy f := by
  obtain ⟨hi,he⟩ := h.past_moment mf hf hr
  have hj : Integrable (fun x => markWeight f (postSample M t x)) standardG :=
    hi.mono' ((markWeight_meas mf).comp (postSample_meas M t)).aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_of_nonneg (markWeight_nonneg _ _)).trans_le
        (pastCost_dominates _ _ _))
  exact ⟨hj,(integral_mono hj hi (fun _ => pastCost_dominates _ _ _)).trans he⟩

end
end V8.RealModel
