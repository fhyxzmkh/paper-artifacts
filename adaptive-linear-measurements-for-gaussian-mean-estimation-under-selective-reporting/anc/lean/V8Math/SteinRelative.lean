import V8Math.RampLogBound

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology
namespace RampField
variable {I : Type} [Fintype I] (r : RampField I) {d : ℝ}

def displacement (d : ℝ) (v : I → ℝ) (a : ℝ) (x : I → ℝ) :=
  ∑ i, (log (millDensity (r.level i) d (x i+a*v i))-log (millDensity (r.level i) d (x i)))

def relative (d : ℝ) (v : I → ℝ) (a : ℝ) (x : I → ℝ) := exp (r.displacement d v a x)

def slopeBound (d : ℝ) (v : I → ℝ) := ∑ i, (|r.level i * millBeta d|+2/d)*|v i|

def rate (d : ℝ) (v : I → ℝ) (x : I → ℝ) := ∑ i, v i*r.score d i x

theorem relative_meas (d : ℝ) (v : I → ℝ) (a : ℝ) : Measurable (r.relative d v a) := by
  apply Measurable.exp
  apply Finset.measurable_fun_sum
  intro i _
  have hm := (millDensity_cont (r.level i) d).measurable.log
  exact (hm.comp ((measurable_pi_apply i).add_const _)).sub (hm.comp (measurable_pi_apply i))

theorem rate_meas (d : ℝ) (v : I → ℝ) : Measurable (r.rate d v) := by
  apply Finset.measurable_fun_sum
  exact fun i _ => (r.score_meas d i).const_mul _

theorem rate_bound (hd : 0 < d) (v : I → ℝ) : UniformBound (r.rate d v) :=
  UniformBound.sum (u := fun i x => v i*r.score d i x) (fun i =>
    (UniformBound.const _).mul (r.score_bound hd i))

theorem slopeBound_nonneg (hd : 0 < d) (v : I → ℝ) : 0 ≤ r.slopeBound d v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem relative_zero (d : ℝ) (v x : I → ℝ) : r.relative d v 0 x = 1 := by
  simp [relative,displacement]

theorem displacement_bound (hd : 0 < d) (v : I → ℝ) (a : ℝ) (x : I → ℝ) :
    |r.displacement d v a x| ≤ r.slopeBound d v * |a| := by
  unfold displacement slopeBound
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  have h := rampLog_lip (r.bound i) hd (x i+a*v i) (x i)
  rw [add_sub_cancel_left,abs_mul a] at h
  exact h.trans_eq (by ring)

theorem relative_bound (hd : 0 < d) (v : I → ℝ) (a : ℝ) : UniformBound (r.relative d v a) := by
  refine ⟨exp (r.slopeBound d v * |a|),(exp_pos _).le,fun x => ?_⟩
  rw [relative,abs_of_pos (exp_pos _),exp_le_exp]
  exact (le_abs_self _).trans (r.displacement_bound hd v a x)

theorem lineDeriv {f : ℝ → ℝ} {x c : ℝ} (h : HasDerivAt f c x) (v : ℝ) :
    HasDerivAt (fun a : ℝ => f (x+a*v)-f x) (v*c) 0 := by
  have h₁ : HasDerivAt (fun a : ℝ => x+a*v) (1*v) 0 :=
    ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add x
  have h₂ : HasDerivAt f c ((fun a : ℝ => x+a*v) 0) := by simpa using h
  have h₃ := (h₂.comp (0:ℝ) h₁).sub_const (f x)
  simpa only [Function.comp_def,one_mul,mul_comm c] using h₃

theorem relative_deriv (hd : 0 < d) (v : I → ℝ) :
    ∀ᵐ x ∂r.law d, HasDerivAt (fun a => r.relative d v a x) (r.rate d v x) 0 := by
  have he (i : I) : ∀ᵐ x ∂r.law d, HasDerivAt
      (fun y => log (millDensity (r.level i) d y)) (r.score d i x) (x i) :=
    (r.eval d i).quasiMeasurePreserving.ae (rampLog_ae (r.bound i) hd)
  filter_upwards [ae_all_iff.mpr he] with x hx
  have h (i : I) : HasDerivAt (fun a : ℝ => log (millDensity (r.level i) d (x i+a*v i)) -
      log (millDensity (r.level i) d (x i))) (v i*r.score d i x) 0 :=
    lineDeriv (hx i) (v i)
  have hu : HasDerivAt (fun a => r.displacement d v a x) (r.rate d v x) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) (A' := fun i => v i*r.score d i x) (fun i _ => h i)
  have hz : r.displacement d v 0 x = 0 := by simp [displacement]
  simpa only [hz,Real.exp_zero,one_mul,relative] using hu.exp

end RampField

end
end V8.RealModel
