import V8Math.RadialWeight

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {q : ℝ} {f : ℝ → ℂ}

theorem circlePower_mass {F : ℂ → ℂ} (q r : ℝ) :
    r * angleIntegral (fun θ => planeMass F q (planePoint r θ)) =
      radiusWeight q r * circlePower F q r := by
  rw [circlePower,angleIntegral,angleIntegral,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  have he : ‖planePoint r θ‖^2 = r^2 := by
    rw [planePoint,norm_mul,phaseVector_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  unfold planeMass planeDensity radiusWeight radialSquare radialValue
  dsimp only
  rw [he,← Real.rpow_natCast_mul (norm_nonneg _)]
  norm_num
  ring

theorem capPhi_radial (hq : 2 ≤ q) (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) :
    Integrable (fun r => radiusWeight q r * circlePower (capEntire f) q r) positiveAxis ∧
    capPhi f q = ∫ r, radiusWeight q r * circlePower (capEntire f) q r ∂positiveAxis := by
  have hp : 0 < q := by linarith
  have mm : Measurable (planeMass (capEntire f) q) :=
    ((capEntire_differentiable hf).continuous.measurable.norm.pow_const _).mul (complexG_density hp).1
  have h := radial_integral mm (planeMass_integrable hq hf hm)
  simp_rw [circlePower_mass] at h
  exact ⟨h.1,(capPhi_plane hp hf).trans h.2⟩

theorem capPhi_tail (hq : 2 ≤ q) (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) :
    Integrable (fun u => circleSlope (capEntire f) q u * radiusSurvival q u) positiveAxis ∧
    capPhi f q - 1 = ∫ u, circleSlope (capEntire f) q u * radiusSurvival q u ∂positiveAxis := by
  let F := capEntire f
  have hF := capEntire_differentiable hf
  have hp : 0 < q := by linarith
  obtain ⟨hi,he⟩ := capPhi_radial hq hf hm
  have hc := (radiusWeight_int hp (le_refl 0)).1.mul_const (2*π)
  have ha : ∀ᵐ r ∂positiveAxis, 0 < r := ae_restrict_mem measurableSet_Ioi
  have ha' : ((fun r => radiusWeight q r * circlePower F q r) -
        fun r => radiusWeight q r * (2*π)) =ᵐ[positiveAxis]
      (fun r => radiusWeight q r * ∫ u in Ioo (0:ℝ) r, circleSlope F q u) := by
    filter_upwards [ha] with r hr
    have hv : circlePower F q r = _ := circlePower_integral hF (capEntire_zero hm) hq hr.le
    rw [Pi.sub_apply,hv,mul_add,add_sub_cancel_left]
  have hu := (hi.sub hc).congr ha'
  have hg := circleSlope_cont hF hq
  have mh : Measurable (radiusWeight q) := by unfold radiusWeight; fun_prop
  obtain ⟨hi',eq⟩ := positive_triangle mh hg.measurable
    (fun _ h => radiusWeight_nonneg hp h.le) (fun _ h => circleSlope_nonneg hF hq h)
    (fun u _ => hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self) hu
  have ht : (fun u => circleSlope F q u * ∫ r in Ioi u, radiusWeight q r) =ᵐ[positiveAxis]
      fun u => circleSlope F q u * radiusSurvival q u := by
    filter_upwards [ha] with u hu'
    rw [(radiusWeight_int hp hu'.le).2]
  refine ⟨hi'.congr ht,?_⟩
  rw [he,← radiusWeight_mass hp,← integral_sub' hi hc,integral_congr_ae ha',eq,
    integral_congr_ae ht]

end
end V8.RealModel
