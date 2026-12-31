import V8Math.ProjectedGainEnvelope
import V8Math.PathEnvelope
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

open Real MeasureTheory Set Filter
open scoped Real Topology Interval
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace V8.RealModel
noncomputable section

/-- Derivative of the gain in the path parameter with the decoder action fixed. -/
def projectedActionGainDerivative (θ ψ y w : ℝ) :=
  2 * ∫ u in (0:ℝ)..w, (y-artanh u)*projectedGainDensity θ ψ u

theorem projected_gain_density_measurable (θ ψ : ℝ) :
    Measurable (projectedGainDensity θ ψ) := by
  unfold projectedGainDensity Real.artanh
  fun_prop

theorem projected_gain_density_slope_measurable (θ ψ y : ℝ) :
    Measurable (fun u => (y-artanh u)*projectedGainDensity θ ψ u) := by
  have h : Measurable (projectedGainDensity θ ψ) := projected_gain_density_measurable θ ψ
  unfold Real.artanh
  fun_prop

theorem projected_gain_density_bounds {θ ψ y w : ℝ} (hθ : |θ| ≤ 3/2)
    (hw : w ∈ Icc (-1:ℝ) 1) :
    ‖projectedGainDensity θ ψ w‖ ≤ 8*(1+|y|)*exp (|ψ|)*projectedGainEnvelope w ∧
      ‖(y-artanh w)*projectedGainDensity θ ψ w‖ ≤
        8*(1+|y|)*exp (|ψ|)*projectedGainEnvelope w := by
  have hg : 0 ≤ projectedGainDensity θ ψ w := by unfold projectedGainDensity; positivity
  have h := projected_gain_density_envelope (ψ := ψ) (y := y) hθ hw
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hg]
  constructor
  · have h₁ : 1 ≤ 1+|y-artanh w| := by linarith only [abs_nonneg (y-artanh w)]
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right h₁ hg).trans h
  · have h₂ : |y-artanh w| ≤ 1+|y-artanh w| := by linarith
    exact (mul_le_mul_of_nonneg_right h₂ hg).trans h

theorem projected_gain_density_integrable {θ ψ y : ℝ} (hθ : |θ| ≤ 3/2) :
    IntervalIntegrable (projectedGainDensity θ ψ) volume (-1) 1 ∧
      IntervalIntegrable (fun u => (y-artanh u)*projectedGainDensity θ ψ u) volume (-1) 1 := by
  let U := Icc (-1:ℝ) 1
  have hE : Integrable projectedGainEnvelope (volume.restrict U) := by
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp
      projected_gain_envelope_integrable
  have he := hE.const_mul (8*(1+|y|)*exp (|ψ|))
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mpr
    refine he.mono' (projected_gain_density_measurable θ ψ).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact (projected_gain_density_bounds (y := y) hθ hu).1
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mpr
    refine he.mono' (projected_gain_density_slope_measurable θ ψ y).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact (projected_gain_density_bounds hθ hu).2

theorem projected_gain_path_envelope {a : ℝ} {s : Set ℝ}
    (hs : s ⊆ pathNear a) (hs' : s ⊆ Icc (-(3/2):ℝ) (3/2)) {ψ y : ℝ → ℝ} (hψ : Continuous ψ) (hy : Continuous y) :
    ∃ M ≥ (0:ℝ), ∀ t ∈ s, ∀ w ∈ Icc (-1:ℝ) 1,
      ‖projectedGainDensity t (ψ t) w‖ ≤ M*projectedGainEnvelope w ∧
      ‖(y t-artanh w)*projectedGainDensity t (ψ t) w‖ ≤ M*projectedGainEnvelope w := by
  let S := Icc (a-1/2) (a+1/2)
  obtain ⟨P, hP⟩ := (isCompact_Icc (a := a-1/2) (b := a+1/2)).exists_bound_of_continuousOn
    hψ.continuousOn
  obtain ⟨Y, hY⟩ := (isCompact_Icc (a := a-1/2) (b := a+1/2)).exists_bound_of_continuousOn
    hy.continuousOn
  let M := 8*(1+max Y 0)*exp P
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M, hM, fun t ht w hw => ?_⟩
  have hS : t ∈ S := ⟨(hs ht).1.le,(hs ht).2.le⟩
  have ht' : |t| ≤ 3/2 := abs_le.mpr (hs' ht)
  have hYt' : |y t| ≤ Y := by simpa only [Real.norm_eq_abs] using hY t hS
  have hYt : |y t| ≤ max Y 0 := hYt'.trans (le_max_left Y 0)
  have hPt : |ψ t| ≤ P := by simpa only [Real.norm_eq_abs] using hP t hS
  have he : 8*(1+|y t|)*exp (|ψ t|) ≤ M :=
    mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right hYt 1) (by norm_num))
      (exp_le_exp.mpr hPt) (exp_pos _).le (by positivity)
  have hb := projected_gain_density_bounds (ψ := ψ t) (y := y t) ht' hw
  have hm := mul_le_mul_of_nonneg_right he (projected_gain_envelope_nonneg w)
  exact ⟨hb.1.trans hm, hb.2.trans hm⟩

/-- Differentiation of the gain includes both actions w = -1 and w = 1. -/
theorem projected_gain_closed_parameter_deriv {a w : ℝ}
    (ha : a ∈ Ioo (-(3/2):ℝ) (3/2))
    (hw : w ∈ Icc (-1:ℝ) 1) {ψ y : ℝ → ℝ}
    (hy : Continuous y) (hψ : ∀ t, HasDerivAt ψ (y t) t) :
    HasDerivAt (fun t => projectedGain t (ψ t) w) (projectedActionGainDerivative a (ψ a) (y a) w) a := by
  let F := fun t u => projectedGainDensity t (ψ t) u
  let G := fun t u => (y t-artanh u)*projectedGainDensity t (ψ t) u
  have hpc := continuous_iff_continuousAt.mpr fun t => (hψ t).continuousAt
  let s := pathNear a ∩ Ioo (-(3/2):ℝ) (3/2)
  have hs : s ∈ 𝓝 a := inter_mem (path_mem a) (Ioo_mem_nhds ha.1 ha.2)
  obtain ⟨M, _, hM⟩ := projected_gain_path_envelope
    (s := s) inter_subset_left (inter_subset_right.trans Ioo_subset_Icc_self) hpc hy
  have sub : uIcc (0:ℝ) w ⊆ Icc (-1:ℝ) 1 := uIcc_subset_Icc (by norm_num) hw
  have sub' : uIcc (0:ℝ) w ⊆ uIcc (-1:ℝ) 1 := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact sub
  have ha' : |a| ≤ 3/2 := abs_le.mpr
    ⟨by linarith only [ha.1], by linarith only [ha.2]⟩
  have hF : IntervalIntegrable (F a) volume 0 w :=
    ((projected_gain_density_integrable (ψ := ψ a) (y := y a) ha').1).mono_set sub'
  have hE : IntervalIntegrable (fun u => M*projectedGainEnvelope u) volume 0 w :=
    (projected_gain_envelope_integrable.const_mul M).mono_set sub'
  have hd (u t : ℝ) : HasDerivAt (fun b => F b u) (G t u) t := by
    have h₁ : HasDerivAt (fun b : ℝ => b * artanh u) (artanh u) t := by
      simpa only [id, one_mul] using (hasDerivAt_id t).mul_const (artanh u)
    have h₂ : HasDerivAt (fun b => ψ b - b * artanh u) (y t-artanh u) t :=
      (hψ t).sub h₁
    have he := h₂.exp.const_mul (√(1-u^2))
    convert he using 1
    · rfl
    · change (y t-artanh u)*(√(1-u^2)*exp (ψ t-t*artanh u)) = _
      ring
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := 0) (b := w) (μ := (volume : Measure ℝ)) (F := F) (F' := G) hs
    (Filter.Eventually.of_forall fun t => (projected_gain_density_measurable t (ψ t)).aestronglyMeasurable)
    hF (projected_gain_density_slope_measurable a (ψ a) (y a)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u hu t ht => (hM t ht u (sub (uIoc_subset_uIcc hu))).2)
    hE (Filter.Eventually.of_forall fun u _ t _ => hd u t)
  exact h.2.const_mul 2

end
end V8.RealModel
