import V8Math.NormalDerivative
import V8Math.PriorModel

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def localCenter (a w t : ℝ) := a+w*t

theorem localCenter_analytic (a w t : ℝ) : AnalyticAt ℝ (localCenter a w) t := by
  unfold localCenter
  fun_prop

theorem localCenter_deriv (a w t : ℝ) : HasDerivAt (localCenter a w) w t := by
  simpa only [mul_one] using! ((hasDerivAt_id' t).const_mul w).const_add a

variable {N : ℕ} {d : (Fin N → ℝ) → ℝ}

theorem normalBias_eq (md : Measurable d) (bd : UniformBound d) (a w : ℝ) :
    (fun t => ∫ x, d x-localCenter a w t ∂normalSample N (localCenter a w t)) =
      fun t => normalExpect d (localCenter a w t)-localCenter a w t := by
  funext t
  rw [integral_sub (bd.integrable md) (integrable_const _),integral_const,probReal_univ,one_smul]
  rfl

theorem normalBias_cov (md : Measurable d) (bd : UniformBound d) (θ w : ℝ) :
    (∫ x, (d x-θ)*(w*normalScore θ x) ∂normalSample N θ) =
    (∫ x, d x*normalScore θ x ∂normalSample N θ)*w := by
  have hs := (normalScore_lp N θ).integrable (by norm_num)
  have hi : Integrable (fun x => d x*normalScore θ x) (normalSample N θ) := by
    simp_rw [fun x => mul_comm (d x) _]
    exact bd.mul_integrable md hs
  simp_rw [show ∀ x : Fin N → ℝ, (d x-θ)*(w*normalScore θ x) =
    d x*normalScore θ x*w - θ*w*normalScore θ x by intro x;ring]
  rw [integral_sub (hi.mul_const _) (hs.const_mul _),integral_mul_const,integral_const_mul,
    normalScore_mean,mul_zero,sub_zero]

def normalPrior (md : Measurable d) (bd : UniformBound d) (a w : ℝ) :
    PriorModel (Fin N → ℝ) w where
  law t := normalSample N (localCenter a w t)
  prob t := normalSample_prob _ _
  err t x := d x-localCenter a w t
  score t x := w*normalScore (localCenter a w t) x
  err_lp t _ := by
    obtain ⟨M,_,hb⟩ := bd
    have h : MemLp d 2 (normalSample N (localCenter a w t)) :=
      MemLp.of_bound md.aestronglyMeasurable M (ae_of_all _ fun x => hb x)
    exact h.sub (memLp_const _)
  score_lp t _ := (normalScore_lp _ _).const_mul w
  centered t _ := by rw [integral_const_mul,normalScore_mean,mul_zero]
  pairing t _ := by
    rw [normalBias_eq md bd,normalBias_cov md bd]
    exact ((normalExpect_deriv md bd _).comp t (localCenter_deriv a w t)).sub
      (localCenter_deriv a w t)

end
end V8.RealModel
