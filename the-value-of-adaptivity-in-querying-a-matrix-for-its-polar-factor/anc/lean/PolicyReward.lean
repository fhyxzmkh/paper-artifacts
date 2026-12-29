import PolicyEnergy
open MeasureTheory ProbabilityTheory Real InnerProductSpace
namespace Polar
noncomputable section

lemma mean_sq_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (hi : Integrable f ν) (hs : Integrable (fun w => f w ^ 2) ν) :
    (∫ w, f w ∂ν)^2 ≤ (∫ w, f w ^ 2 ∂ν) := by
  let m := ∫ w, f w ∂ν
  have ha := hi.const_mul (2*m)
  have h := integral_mono (ha.sub (integrable_const (m^2))) hs
    (fun w => show 2*m*f w-m^2 ≤ f w^2 from by nlinarith [sq_nonneg (f w-m)])
  simp only [Pi.sub_apply] at h
  rw [integral_sub ha (integrable_const _),integral_const_mul] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  unfold m at h
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {H : Type*} [MeasurableSpace H]
local notation "gMeasure" => (stdGaussian E)

lemma norm_std_int : Integrable (fun x : E => ‖x‖) gMeasure :=
  (IsGaussian.integrable_id (μ:=gMeasure)).norm

lemma est_int (s : State E H) : Integrable (fun x => ‖est s x‖) gMeasure :=
  norm_std_int.mono' (est_meas s).norm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [norm_norm]; exact est_le s x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma decision_bound (x w : E) {C : ℝ} (hw : ‖w‖ ≤ C) :
    ‖⟪w,x⟫_ℝ‖ ≤ C * ‖x‖ :=
  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))

lemma reward_int (s : State E H) {W : H → E} {C : ℝ}
    (mw : Measurable W) (bw : ∀ h, ‖W h‖ ≤ C) :
    Integrable (fun x => ⟪W (s.hist x),x⟫_ℝ) gMeasure := by
  refine (norm_std_int.const_mul C).mono'
    (show Measurable (fun x => ⟪W (s.hist x),x⟫_ℝ) by have := s.mhist; fun_prop).aestronglyMeasurable ?_
  exact ae_of_all _ fun _ => decision_bound _ _ (bw _)

theorem reward_projection (s : State E H) {W : H → E} {C : ℝ}
    (mw : Measurable W) (bw : ∀ h, ‖W h‖ ≤ C) :
    (∫ x, ⟪W (s.hist x),x⟫_ℝ ∂gMeasure) = ∫ x, ⟪W (s.hist x),est s x⟫_ℝ ∂gMeasure := by
  rw [posterior_integral s (f:=fun y => ⟪W y.1,y.2⟫_ℝ)
    (by fun_prop) (reward_int s mw bw)]
  apply integral_congr_ae
  filter_upwards with x
  let L := (innerSL ℝ (W (s.hist x))).comp (s.R (s.hist x))
  have hl : Integrable (fun z => L z) gMeasure := L.integrable_comp IsGaussian.integrable_id
  simp_rw [inner_add_right]
  change (∫ z, ⟪W (s.hist x),est s x⟫_ℝ + L z ∂gMeasure) = _
  rw [integral_add (integrable_const _) hl,integral_strongDual_stdGaussian]
  simp

theorem reward_ceiling (q : Policy E) (k : ℕ) {W : Answers k → E} {C : ℝ}
    (mw : Measurable W) (bw : ∀ h, ‖W h‖ ≤ C) (hc : 0 ≤ C) :
    (∫ x, ⟪W ((play q k).hist x),x⟫_ℝ ∂gMeasure) ≤ C * √(k:ℝ) := by
  rw [reward_projection _ mw bw]
  let s := play q k
  have h := (mean_sq_le (est_int s) (est_sq_int s)).trans (adaptive_energy q k)
  have hi : Integrable (fun x => ⟪W (s.hist x), est s x⟫_ℝ) gMeasure :=
    ((est_int s).const_mul C).mono'
      (show Measurable (fun x => ⟪W (s.hist x),est s x⟫_ℝ) by have := s.mhist; have := est_meas s; fun_prop).aestronglyMeasurable
      (ae_of_all _ fun _ => decision_bound _ _ (bw _))
  apply (integral_mono hi ((est_int s).const_mul C)
    (fun x => (le_abs_self _).trans (decision_bound _ _ (bw _)))).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le h) hc

end
end Polar

#print axioms Polar.mean_sq_le
#print axioms Polar.norm_std_int
#print axioms Polar.est_int
#print axioms Polar.decision_bound
#print axioms Polar.reward_int
#print axioms Polar.reward_projection
#print axioms Polar.reward_ceiling
