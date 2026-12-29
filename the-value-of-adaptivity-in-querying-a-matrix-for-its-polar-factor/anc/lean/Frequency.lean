import Spectral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
open Real MeasureTheory Filter Topology Set
namespace Polar
noncomputable section

def logKernel (x t : ℝ) := log (1 + x^2/t^2)
def logPrim (x t : ℝ) := t*log (t^2+x^2) - 2*(t*log t) + 2*|x| *arctan (t/|x|)

lemma log_rewrite (x : ℝ) {t : ℝ} (ht : 0 < t) :
    logKernel x t = log (t^2+x^2)-2*log t := by
  have e : 1+x^2/t^2 = (t^2+x^2)/t^2 := by field_simp
  rw [logKernel,e,Real.log_div (by positivity) (by positivity),Real.log_pow]
  norm_num

lemma logPrim_deriv {x t : ℝ} (hx : x ≠ 0) (ht : 0 < t) :
    HasDerivAt (logPrim x) (logKernel x t) t := by
  have hh := abs_pos.mpr hx
  have h1 := (hasDerivAt_id' t).mul
    ((((hasDerivAt_id' t).pow 2).add_const (x^2)).log (by dsimp; positivity))
  have h2 := ((hasDerivAt_id' t).mul (Real.hasDerivAt_log ht.ne')).const_mul 2
  have h3 := ((hasDerivAt_arctan (t/|x|)).comp t
    ((hasDerivAt_id' t).div_const |x|)).const_mul (2*|x|)
  rw [log_rewrite x ht]
  convert (h1.sub h2).add h3 using 1
  · rfl
  simp only [Pi.pow_apply]
  field_simp
  simp only [sq_abs]
  ring

lemma logPrim_limit {x : ℝ} (hx : x ≠ 0) :
    Tendsto (logPrim x) atTop (𝓝 (π*|x|)) := by
  have h : Tendsto (fun t : ℝ => t*logKernel x t) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (show Tendsto (fun t : ℝ => x^2/t) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_id)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact mul_nonneg ht.le (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      have hlog : logKernel x t ≤ x^2/t^2 := by
        unfold logKernel
        linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+x^2/t^2)]
      exact (mul_le_mul_of_nonneg_left hlog ht.le).trans (by field_simp; exact le_rfl)
  have ha := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp
    (tendsto_id.atTop_div_const (abs_pos.mpr hx))).const_mul (2*|x|)
  have hm := h.add ha
  rw [show (0:ℝ)+2*|x| *(π/2) = π*|x| by ring] at hm
  apply hm.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Function.comp_apply,id,logPrim,log_rewrite x ht]
  ring

theorem log_integral (x : ℝ) :
    Integrable (logKernel x) posLine ∧
    (∫ t, logKernel x t ∂posLine) = π*|x| := by
  by_cases hx : x = 0
  · subst x
    have hz : logKernel 0 = 0 := by ext t; simp [logKernel]
    simp [hz]
  have hc : Continuous (logPrim x) := by
    have h1 : Continuous (fun t : ℝ => log (t^2+x^2)) :=
      Continuous.log (by fun_prop) (fun t => by positivity)
    exact (continuous_id.mul h1 |>.sub (continuous_const.mul Real.continuous_mul_log)).add
      (continuous_const.mul (by fun_prop))
  have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivAt (logPrim x) (logKernel x t) t :=
    fun _ ht => logPrim_deriv hx ht
  have hn : ∀ t ∈ Ioi (0:ℝ), 0 ≤ logKernel x t := fun _ _ =>
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hh := hc.continuousWithinAt (x:=0) (s:=Ici 0)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hh hd hn (logPrim_limit hx),?_⟩
  unfold posLine
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hh hd hn (logPrim_limit hx)]
  simp [logPrim]

theorem spectral_log_formula {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hm : Integrable (fun x : ℝ => |x|) ν) :
    (∫ t, ∫ x, logKernel x t ∂ν ∂posLine) = π * ∫ x, |x| ∂ν := by
  have h : Integrable (Function.uncurry logKernel) (ν.prod posLine) := by
    have meas : Measurable (Function.uncurry logKernel) := by
      unfold Function.uncurry logKernel
      fun_prop
    rw [integrable_prod_iff meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x => (log_integral x).1,?_⟩
    have he (x t : ℝ) : ‖logKernel x t‖ = logKernel x t :=
      Real.norm_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    change Integrable (fun x => ∫ t, ‖logKernel x t‖ ∂posLine) ν
    simp_rw [he, show ∀ x, (∫ t, logKernel x t ∂posLine) = π*|x| from fun x => (log_integral x).2]
    exact hm.const_mul π
  rw [← integral_integral_swap (f:=logKernel) h]
  simp_rw [show ∀ x, (∫ t, logKernel x t ∂posLine) = π*|x| from fun x => (log_integral x).2]
  rw [integral_const_mul]

/-- One-sided version of dominated convergence, so no pointwise limit of
the determinant differences is needed. Negation gives the upper bound. -/
theorem frequency_lower (F : ℕ → ℝ → ℝ) (L : ℝ → ℝ) (x K : ℝ)
    (iL : Integrable L posLine)
    (meas : ∀ n, AEStronglyMeasurable (F n) posLine)
    (dom : ∀ n, ∀ᵐ t ∂posLine, ‖F n t‖ ≤ K*logKernel x t)
    (point : ∀ t : ℝ, 0 < t → ∀ b < L t, ∀ᶠ n in atTop, b < F n t) :
    ∀ b < ∫ t, L t ∂posLine, ∀ᶠ n in atTop, b < ∫ t, F n t ∂posLine := by
  let G := fun n t => min (F n t) (L t)
  have iB := (log_integral x).1.const_mul K
  have iF (n) : Integrable (F n) posLine := iB.mono' (meas n) (dom n)
  have iG (n) : Integrable (G n) posLine := (iF n).inf iL
  have conv : Tendsto (fun n => ∫ t, G n t ∂posLine) atTop (𝓝 (∫ t, L t ∂posLine)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t => K*logKernel x t + ‖L t‖) (fun n => (iG n).aestronglyMeasurable)
      (iB.add iL.norm) ?_ ?_
    · intro n
      filter_upwards [dom n] with t ht
      unfold G
      rcases min_choice (F n t) (L t) with he|he <;> rw [he] <;>
        linarith [norm_nonneg (F n t),norm_nonneg (L t)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      apply tendsto_order.mpr
      exact ⟨fun b hb => (point t ht b hb).mono (fun _ h => lt_min h hb),
        fun _ hb => Eventually.of_forall fun _ => lt_of_le_of_lt (min_le_right _ _) hb⟩
  intro b hb
  filter_upwards [conv.eventually (lt_mem_nhds hb)] with n hn
  exact lt_of_lt_of_le hn (integral_mono (iG n) (iF n) fun _ => min_le_left _ _)

end
end Polar

#print axioms Polar.log_rewrite
#print axioms Polar.logPrim_deriv
#print axioms Polar.logPrim_limit
#print axioms Polar.log_integral
#print axioms Polar.spectral_log_formula
#print axioms Polar.frequency_lower
