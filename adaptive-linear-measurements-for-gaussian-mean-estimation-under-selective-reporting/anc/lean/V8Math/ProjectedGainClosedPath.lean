import V8Math.ProjectedGainClosedParameter
import V8Math.PathDerivative
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Real MeasureTheory Set Filter
open scoped Real Topology Interval
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace V8.RealModel
noncomputable section

private theorem projected_gain_integral_bound {w M : ℝ} (hw : w ∈ Icc (-1:ℝ) 1) (hM : 0 ≤ M)
    {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∀ u ∈ Icc (-1:ℝ) 1, ‖f u‖ ≤ M*projectedGainEnvelope u) :
    |2 * (∫ u in (0:ℝ)..w, f u)| ≤
      2 * (∫ u in Icc (-1:ℝ) 1, M*projectedGainEnvelope u) := by
  let U := Icc (-1:ℝ) 1
  let V := uIoc (0:ℝ) w
  let E := fun u => M*projectedGainEnvelope u
  have sub : V ⊆ U := uIoc_subset_uIcc.trans (uIcc_subset_Icc (by norm_num) hw)
  have hE : IntegrableOn E U volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp
      (projected_gain_envelope_integrable.const_mul M)
  have he : ∀ u, 0 ≤ E u := fun u => mul_nonneg hM (projected_gain_envelope_nonneg u)
  have hEV : IntegrableOn E V volume := hE.mono_set sub
  have hBV : ∀ᵐ u ∂volume.restrict V, ‖f u‖ ≤ E u := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    exact hb u (sub hu)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), ← Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_)
    (by norm_num)
  calc
    _ ≤ ∫ u in V, E u := integral_mono_ae (hEV.mono' hf.aestronglyMeasurable hBV).norm hEV hBV
    _ ≤ ∫ u in U, E u := setIntegral_mono_set hE (ae_of_all _ he) (ae_of_all _ sub)

def projectedGainParameterClip (t : ℝ) := max (-(3/2)) (min (3/2) t)

theorem projected_gain_parameter_clip_eq {t : ℝ} (ht : t ∈ Icc (-(3/2):ℝ) (3/2)) :
    projectedGainParameterClip t = t := by
  simp only [projectedGainParameterClip, min_eq_right ht.2, max_eq_right ht.1]

private theorem projected_gain_parameter_clip_bound (t : ℝ) :
    |projectedGainParameterClip t| ≤ 3/2 := by
  apply abs_le.mpr
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem projected_gain_continuousOn {θ ψ : ℝ} (hθ : |θ| ≤ 3/2) :
    ContinuousOn (projectedGain θ ψ) (Icc (-1:ℝ) 1) := by
  have hi := (projected_gain_density_integrable (ψ := ψ) (y := 0) hθ).1
  have h := intervalIntegral.continuousOn_primitive_interval' hi
    (by norm_num [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] : (0:ℝ) ∈ uIcc (-1:ℝ) 1)
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at h
  exact continuousOn_const.mul h

theorem projected_gain_derivative_continuousOn {θ ψ y : ℝ} (hθ : |θ| ≤ 3/2) :
    ContinuousOn (projectedActionGainDerivative θ ψ y) (Icc (-1:ℝ) 1) := by
  have hi := (projected_gain_density_integrable (ψ := ψ) (y := y) hθ).2
  have h := intervalIntegral.continuousOn_primitive_interval' hi
    (by norm_num : (0:ℝ) ∈ uIcc (-1:ℝ) 1)
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at h
  exact continuousOn_const.mul h

private theorem measurable_closed_action_comp {X : Type} [MeasurableSpace X]
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1:ℝ) 1)) {w : X → ℝ}
    (mw : Measurable w) (hw : ∀ x, w x ∈ Icc (-1:ℝ) 1) :
    Measurable (fun x => f (w x)) := by
  let T := Icc (-1:ℝ) 1
  let A (v : T) : ℝ := f v.1
  let W (x : X) : T := ⟨w x, hw x⟩
  have hA : Continuous A := continuousOn_iff_continuous_domRestrict.mp hf
  have mA : Measurable A := hA.measurable
  have mW : Measurable W := mw.subtype_mk
  exact mA.comp mW

/-- The gain and derivative satisfy the regular score-test hypotheses for all clipped actions. -/
theorem projected_gain_closed_bounded_path {X : Type} [MeasurableSpace X] {a : ℝ}
    (ha : a ∈ pathInterval) {ψ y : ℝ → ℝ}
    (hy : Continuous y) (hψ : ∀ t, HasDerivAt ψ (y t) t)
    {w : X → ℝ} (mw : Measurable w) (hw : ∀ x, w x ∈ Icc (-1:ℝ) 1) :
    BoundedPath a (fun t x => projectedGain (projectedGainParameterClip t) (ψ t) (w x))
      (fun x => projectedActionGainDerivative a (ψ a) (y a) (w x)) ∧
    UniformBound (fun x => projectedActionGainDerivative a (ψ a) (y a) (w x)) := by
  have hI {t : ℝ} (ht : t ∈ pathNear a) : t ∈ Ioo (-(3/2):ℝ) (3/2) :=
    ⟨by linarith only [ha.1, ht.1], by linarith only [ha.2, ht.2]⟩
  have ha' : a ∈ pathNear a := mem_of_mem_nhds (path_mem a)
  have hmeas (t : ℝ) :
      Measurable (fun x => projectedGain (projectedGainParameterClip t) (ψ t) (w x)) := by
    have ht := projected_gain_continuousOn (ψ := ψ t) (projected_gain_parameter_clip_bound t)
    exact measurable_closed_action_comp ht mw hw
  have hmeas' : Measurable (fun x => projectedActionGainDerivative a (ψ a) (y a) (w x)) := by
    have ha'' : |a| ≤ 3/2 := abs_le.mpr ⟨(hI ha').1.le,(hI ha').2.le⟩
    have ht := projected_gain_derivative_continuousOn (ψ := ψ a) (y := y a) ha''
    exact measurable_closed_action_comp ht mw hw
  have hd (t : ℝ) (ht : t ∈ pathNear a) (x : X) :
      HasDerivAt (fun b => projectedGain (projectedGainParameterClip b) (ψ b) (w x))
        (projectedActionGainDerivative t (ψ t) (y t) (w x)) t := by
    refine (projected_gain_closed_parameter_deriv (hI ht) (hw x) hy hψ).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (hI ht).1 (hI ht).2] with b hb
    rw [projected_gain_parameter_clip_eq ⟨hb.1.le, hb.2.le⟩]
  have hp := continuous_iff_continuousAt.mpr fun t => (hψ t).continuousAt
  obtain ⟨M, hM, hb⟩ := projected_gain_path_envelope (s := pathNear a) Subset.rfl
    (fun t ht => ⟨(hI ht).1.le,(hI ht).2.le⟩) hp hy
  let C := 2*∫ u in Icc (-1:ℝ) 1, M*projectedGainEnvelope u
  have hC : 0 ≤ C := mul_nonneg (by norm_num)
    (integral_nonneg fun u => mul_nonneg hM (projected_gain_envelope_nonneg u))
  have hF (t : ℝ) (ht : t ∈ pathNear a) (x : X) :
      |projectedGain (projectedGainParameterClip t) (ψ t) (w x)| ≤ C := by
    rw [projected_gain_parameter_clip_eq ⟨(hI ht).1.le, (hI ht).2.le⟩]
    exact projected_gain_integral_bound (hw x) hM (projected_gain_density_measurable t (ψ t))
      (fun u hu => (hb t ht u hu).1)
  have hG (t : ℝ) (ht : t ∈ pathNear a) (x : X) :
      |projectedActionGainDerivative t (ψ t) (y t) (w x)| ≤ C :=
    projected_gain_integral_bound (hw x) hM (projected_gain_density_slope_measurable t (ψ t) (y t))
      (fun u hu => (hb t ht u hu).2)
  refine ⟨⟨hmeas, hmeas', hd a ha', C, fun x => ⟨fun t ht => hF t ht x, ?_⟩⟩,
    ⟨C, hC, fun x => hG a ha' x⟩⟩
  intro t ht u hu
  have h := (convex_Ioo (a-1/2) (a+1/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun b hbt => (hd b hbt x).hasDerivWithinAt)
    (fun b hbt => by rw [Real.norm_eq_abs]; exact hG b hbt x) hu ht
  simpa only [Real.norm_eq_abs] using h

end
end V8.RealModel
