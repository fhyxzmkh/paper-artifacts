import V8Math.ProjectedGain
import V8Math.ProjectedTangent
import Mathlib.MeasureTheory.Function.L2Space

open Real MeasureTheory Set Filter
open scoped Real Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

theorem projected_artanh_deriv {z : ℝ} (hz : z ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt artanh (1/(1-z^2)) z := by
  let f : ℝ → ℝ := fun x => (1+x)/(1-x)
  have hd : 0 < 1-z := sub_pos.mpr hz.2
  have hn : 0 < 1+z := by linarith only [hz.1]
  have hzq : 0 < 1-z^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one z).mpr (abs_lt.mpr hz))
  have hf : HasDerivAt f ((1*(1-z)-(1+z)*(-1))/(1-z)^2) z :=
    ((hasDerivAt_id z).const_add 1).div ((hasDerivAt_id z).const_sub 1) hd.ne'
  have hg := (hf.log (div_ne_zero hn.ne' hd.ne')).const_mul (1/2)
  have h : HasDerivAt (fun x => (1/2)*log (f x)) (1/(1-z^2)) z := by
    convert hg using 1
    unfold f
    field_simp [hd.ne', hn.ne', hzq.ne']
    ring
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hz.1 hz.2] with x hx
  exact artanh_eq_half_log (Ioo_subset_Icc_self hx)

private theorem projected_gain_primitive_deriv (θ ψ : ℝ) {z : ℝ} (hz : z ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun x => projectedKernelSlope θ ψ (artanh x))
      (2 * (√(1-z^2) * exp (ψ-θ*artanh z))) z := by
  have hc := (projected_kernel_slope_deriv θ ψ (artanh z)).comp z (projected_artanh_deriv hz)
  convert hc using 1
  · rfl
  · have hzq : 0 < 1-z^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one z).mpr (abs_lt.mpr hz))
    rw [projectedCurvature, cosh_artanh hz, one_div, inv_pow, div_inv_eq_mul]
    have h : √(1-z^2)^3 = (1-z^2)*√(1-z^2) := by
      rw [pow_succ, sq_sqrt hzq.le]
    rw [h]
    field_simp [hzq.ne']

/-- Convert the bounded action integral into the derivative of \(K_\theta\) in log-odds coordinates. -/
theorem projected_gain_to_kernel_slope (θ ψ : ℝ) {w : ℝ} (hw : w ∈ Ioo (-1:ℝ) 1) :
    projectedGain θ ψ w = projectedKernelSlope θ ψ (artanh w) := by
  have hsub : uIcc (0:ℝ) w ⊆ Ioo (-1:ℝ) 1 := by
    intro z hz
    rcases le_total 0 w with h | h
    · rw [uIcc_of_le h] at hz
      exact ⟨lt_of_lt_of_le (by norm_num) hz.1, hz.2.trans_lt hw.2⟩
    · rw [uIcc_of_ge h] at hz
      exact ⟨hw.1.trans_le hz.1, lt_of_le_of_lt hz.2 (by norm_num)⟩
  have hcon : ContinuousOn (fun z : ℝ => 2 * (√(1-z^2) * exp (ψ-θ*artanh z))) (uIcc 0 w) := by
    intro z hz
    have ha := (projected_artanh_deriv (hsub hz)).continuousAt
    have hid : ContinuousAt (fun x : ℝ => x) z := continuousAt_id
    have hb : ContinuousAt (fun x : ℝ => 1-x^2) z := continuousAt_const.sub (hid.pow 2)
    have he : ContinuousAt (fun x : ℝ => ψ-θ*artanh x) z :=
      continuousAt_const.sub (continuousAt_const.mul ha)
    have he' : ContinuousAt (fun x : ℝ => exp (ψ-θ*artanh x)) z :=
      Real.continuous_exp.continuousAt.comp he
    have htwo : ContinuousAt (fun _ : ℝ => (2:ℝ)) z := continuousAt_const
    exact (htwo.mul (hb.sqrt.mul he')).continuousWithinAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz => projected_gain_primitive_deriv θ ψ (hsub hz)) hcon.intervalIntegrable
  simpa only [projectedGain, artanh_zero, projectedKernelSlope, intervalIntegral.integral_same,
    sub_zero, intervalIntegral.integral_const_mul] using hi

/-- Before integration along the path, gain relative to the zero action is the difference
of the two endpoint expectations. Actions are normalized to the endpoints \(-1\) and \(1\). -/
theorem projected_gain_payoff {Ω : Type} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {w : Ω → ℝ}
    (mw : Measurable w) (hw : ∀ x, w x ∈ Icc (-1:ℝ) 1) :
    1 - ((∫ x, (w x-1)^2 ∂P) + (∫ x, (w x+1)^2 ∂Q))/2 =
      ((∫ x, projectedGain 1 0 (w x) ∂P) - (∫ x, projectedGain (-1) 0 (w x) ∂Q))/2 := by
  have hbound (x : Ω) : ‖w x‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (hw x)
  have hp : MemLp w 2 P :=
    MemLp.of_bound mw.aestronglyMeasurable 1 (ae_of_all _ hbound)
  have hq : MemLp w 2 Q :=
    MemLp.of_bound mw.aestronglyMeasurable 1 (ae_of_all _ hbound)
  have hp' : Integrable (fun x => (w x-1)^2) P := (hp.sub (memLp_const 1)).integrable_sq
  have hq' : Integrable (fun x => (w x+1)^2) Q := (hq.add (memLp_const 1)).integrable_sq
  have heP : (∫ x, projectedGain 1 0 (w x) ∂P) = 1 - (∫ x, (w x-1)^2 ∂P) := by
    calc
      _ = ∫ x, 1 - (w x-1)^2 ∂P := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by dsimp only; rw [projected_gain_endpoint (Or.inr rfl) (hw x)]; ring
      _ = _ := by rw [integral_sub (integrable_const _) hp', integral_const]; simp
  have heQ : (∫ x, projectedGain (-1) 0 (w x) ∂Q) = (∫ x, (w x+1)^2 ∂Q) - 1 := by
    calc
      _ = ∫ x, (w x+1)^2 - 1 ∂Q := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by dsimp only; rw [projected_gain_endpoint (Or.inl rfl) (hw x)]; ring
      _ = _ := by rw [integral_sub hq' (integrable_const _), integral_const]; simp
  rw [heP, heQ]
  ring

end
end V8.RealModel
