import V8Math.NormalPrior

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N : ℕ} {d : (Fin N → ℝ) → ℝ}

theorem normalPrior_info (md : Measurable d) (bd : UniformBound d) (a w : ℝ) :
    (normalPrior md bd a w).info = fun _ => w^2*N := by
  funext t
  change (∫ x, (w*normalScore (localCenter a w t) x)^2 ∂normalSample N (localCenter a w t)) = _
  simp_rw [mul_pow]
  rw [integral_const_mul,normalScore_info]

theorem normalPrior_bias (md : Measurable d) (bd : UniformBound d) (a w t : ℝ) :
    AnalyticAt ℝ (normalPrior md bd a w).bias t := by
  change AnalyticAt ℝ (fun s =>
    ∫ x, d x-localCenter a w s ∂normalSample N (localCenter a w s)) t
  rw [normalBias_eq md bd]
  have h := localCenter_analytic a w t
  exact ((normalExpect_analytic md bd _).comp h).sub h

theorem normal_loss_identity (md : Measurable d) (bd : UniformBound d) (θ : ℝ) :
    (∫ x, (d x-θ)^2 ∂normalSample N θ) =
    normalExpect (fun x => d x^2) θ - 2*θ*normalExpect d θ + θ^2 := by
  have hi := bd.sq.integrable (μ := normalSample N θ) (md.pow_const 2)
  have hj := (bd.integrable (μ := normalSample N θ) md).const_mul (2*θ)
  have hk : Integrable (fun x => d x^2-2*θ*d x) (normalSample N θ) := hi.sub hj
  simp_rw [show ∀ x, (d x-θ)^2 = d x^2-2*θ*d x+θ^2 by intro x;ring]
  rw [integral_add hk (integrable_const _),integral_sub hi hj,integral_const_mul,integral_const,
    probReal_univ,one_smul]
  rfl

theorem normalPrior_loss (md : Measurable d) (bd : UniformBound d) (a w : ℝ) :
    Continuous (normalPrior md bd a w).loss := by
  have hd := continuous_iff_continuousAt.mpr (fun t => (normalExpect_analytic md bd t).continuousAt)
  have hs : Continuous (normalExpect (fun x => d x^2)) :=
    continuous_iff_continuousAt.mpr (fun t => (normalExpect_analytic (md.pow_const 2)
      bd.sq t).continuousAt)
  have hc : Continuous (localCenter a w) := by unfold localCenter;fun_prop
  change Continuous (fun t => ∫ x, (d x-localCenter a w t)^2 ∂normalSample N (localCenter a w t))
  simp_rw [normal_loss_identity md bd]
  exact ((hs.comp hc).sub ((continuous_const.mul hc).mul (hd.comp hc))).add (hc.pow 2)

theorem normal_van_trees (md : Measurable d) (bd : UniformBound d) (a : ℝ) {w : ℝ}
    (hw : 0 < w) :
    w^2/(w^2*N+π^2) ≤ priorAverage (fun t =>
      ∫ x, (d x-localCenter a w t)^2 ∂normalSample N (localCenter a w t)) := by
  have hb : Continuous (deriv (normalPrior md bd a w).bias) :=
    continuous_iff_continuousAt.mpr (fun t => (normalPrior_bias md bd a w t).deriv.continuousAt)
  have hr : PriorIntegrable (normalPrior md bd a w).loss :=
    (priorDensity_cont.mul (normalPrior_loss md bd a w)).intervalIntegrable _ _
  have hj : PriorIntegrable (normalPrior md bd a w).info := by
    rw [normalPrior_info]
    exact prior_integrable_const _
  have hh := (normalPrior md bd a w).van_trees hw hb.continuousOn hr hj
  rw [normalPrior_info,prior_expect_const] at hh
  exact hh

end
end V8.RealModel
