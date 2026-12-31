import V8Math.PosteriorSquare
import V8Math.PilotGood

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {M t : ℝ} {f : ℝ → ℝ}

theorem postSample_integrable (M : ℝ) (hl : t < 1) (mf : Measurable f) :
    Integrable (fun x => f (postSample M t x)) standardG ↔
    Integrable (fun u => f u * postRatio M t u) standardG := by
  have h := postRatio_law M hl
  have he := integrable_map_measure (μ := standardG) mf.aestronglyMeasurable
    (postSample_meas M t).aemeasurable
  rw [h.2.2,integrable_withDensity_iff h.1.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at he
  simp_rw [ENNReal.toReal_ofReal (h.2.1 _)] at he
  exact he.symm

theorem postFactor_bound (hM : |M| ≤ 1) (ht : 0 ≤ t) (hl : t ≤ 1/2) :
    postFactor M t-1 ≤ 6*(M^2+t^2) := by
  have hm : M^2 ≤ 1 := by nlinarith [sq_abs M,abs_nonneg M]
  have ha : M^2/(1+t) ≤ M^2 := div_le_self (sq_nonneg _) (by linarith)
  have he : Real.exp (M^2/(1+t)) ≤ 1+3*M^2 := by
    refine (Real.exp_le_exp.mpr ha).trans ?_
    have hu : Real.exp (M^2) ≤ 3 :=
      (Real.exp_le_exp.mpr hm).trans (by linarith [Real.exp_one_lt_d9])
    have hd := Real.add_one_le_exp (-(M^2))
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at hd
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg M)]
  have hp : 0 < 1-t^2 := by nlinarith
  have hr : 1/2 ≤ √(1-t^2) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hp.le]
    nlinarith
  have hu : √(1-t^2) ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [Real.sq_sqrt hp.le]
    nlinarith
  have hw : 1-t^2 ≤ √(1-t^2) := by
    nlinarith [Real.sq_sqrt hp.le]
  rw [postFactor,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ M^2+t^2 by positivity)]

theorem postRatio_chi_bound (hM : |M| ≤ 1) (ht : 0 ≤ t) (hl : t ≤ 1/2) :
    (∫ u, (postRatio M t u-1)^2 ∂standardG) ≤ 6*(M^2+t^2) :=
  (postRatio_chi M ht (by linarith)).trans_le (postFactor_bound hM ht hl)

theorem postMean_shift (hM : |M| ≤ 1) (ht : 0 ≤ t) (hl : t ≤ 1/2)
    (mf : Measurable f) (hf : MemLp f 2 standardG) :
    ((∫ x, f (postSample M t x) ∂standardG) - (∫ x, f x ∂standardG))^2 ≤
      (∫ x, f x^2 ∂standardG) * (6*(M^2+t^2)) := by
  have hu : t < 1 := by linarith
  have hr := (postRatio_second M ht hu).1
  have hd : MemLp (fun x => postRatio M t x-1) 2 standardG := hr.sub (memLp_const _)
  rw [(postRatio_law M hu).expect (postSample_meas _ _) mf,
    ← integral_sub (f := fun x => f x * postRatio M t x) (hf.integrable_mul hr) (hf.integrable (by norm_num))]
  have hc := pow_le_pow_left₀ (abs_nonneg _) (integral_cauchy hf hd) 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hc
  simp only [mul_sub,mul_one] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (postRatio_chi_bound hM ht hl)
    (integral_nonneg fun _ => sq_nonneg _))

end
end V8.RealModel
