import V8Math.SignControl

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {r s : ℝ}

theorem sign_local_deriv {F G : ℝ → ℝ → ℝ} (hr : |r| < 0.8)
    (hf : ∀ t, Measurable (F t)) (hi : Integrable (F r) standardG) (hg : Measurable (G r))
    (hb : ∀ t, |t| ≤ 0.8 → ∀ x, |G t x| ≤ 4*|x|+4)
    (hd : ∀ t, |t| ≤ 0.8 → ∀ x, HasDerivAt (fun t => F t x) (G t x) t) :
    HasDerivAt (fun t => ∫ x, F t x ∂standardG) (∫ x, G r x ∂standardG) r := by
  have ho : IsOpen {t : ℝ | |t| < 0.8} := isOpen_lt continuous_id.abs continuous_const
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (s := {t : ℝ | |t| < 0.8}) (ho.mem_nhds hr)
    (Eventually.of_forall fun t => (hf t).aestronglyMeasurable)
    hi hg.aestronglyMeasurable
    (ae_of_all _ fun x t ht => hb t (le_of_lt ht) x)
    (((standardG_memLp.integrable (by norm_num)).abs.const_mul (4:ℝ)).add (integrable_const 4))
    (ae_of_all _ fun x t ht => hd t (le_of_lt ht) x)).2

theorem smoothSign_mean_deriv (v : ℝ) (hr : |r| < 0.8) :
    HasDerivAt (fun t => ∫ x, smoothSign v t x ∂standardG) 0 r := by
  have h := sign_local_deriv (F := smoothSign v) (G := signChange v) hr
    (fun t => (smoothSign_cont v t).measurable)
    ((smoothSign_bd v r).integrable (smoothSign_cont v r).measurable) (signChange_meas v r)
    (fun t ht x => (signChange_bound v x ht).trans (by linarith [abs_nonneg x]))
    (fun t ht x => smoothSign_r v x ht)
  have hz := signChange_stein v hr.le (UniformBound.const 1) (UniformBound.const 0)
    measurable_const (fun x => hasDerivAt_const x (1:ℝ))
  simp only [mul_one,mul_zero,integral_zero] at hz
  rwa [hz] at h

theorem smoothSign_zero (v x : ℝ) : smoothSign v 0 x = oddGaussianTail v := by
  simp [smoothSign,corrArg,corrSd]

theorem smoothSign_mean (v : ℝ) (hr : |r| < 0.8) :
    (∫ x, smoothSign v r x ∂standardG) = oddGaussianTail v := by
  have h : ∀ t ∈ uIcc 0 r, |t| < 0.8 := by
    intro t ht
    have h1 := abs_lt.mp hr
    exact abs_lt.mpr ⟨lt_of_lt_of_le (lt_min (by norm_num) h1.1) ht.1,
      lt_of_le_of_lt ht.2 (max_lt (by norm_num) h1.2)⟩
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => ∫ x, smoothSign v t x ∂standardG) (f' := fun _ => 0)
    (fun t ht => smoothSign_mean_deriv v (h t ht)) intervalIntegrable_const
  simp [smoothSign_zero] at hi
  exact (sub_eq_zero.mp hi.symm)

theorem signChange_cross (v s : ℝ) (hr : |r| ≤ 0.8) (hs : |s| ≤ 0.8) :
    (∫ x, signChange v r x * smoothSign v s x ∂standardG) =
      s * ∫ x, signKernel v r x * signKernel v s x ∂standardG := by
  have hb : UniformBound (signKernel v s) := ⟨2,by norm_num,fun x => signKernel_bound v x hs⟩
  rw [signChange_stein v hr (smoothSign_bd v s) ((UniformBound.const s).mul hb)
    ((signKernel_cont v s).measurable.const_mul _) (smoothSign_x v s),← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

end
end V8.RealModel
