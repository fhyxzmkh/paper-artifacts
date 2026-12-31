import V8Math.GaussianRows

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

/-- Translation of the Gaussian reference, including its normalizing factor. -/
def shiftLikelihood (a y : ℝ) := Real.exp (a*y - a^2/2)

theorem shiftLikelihood_meas (a : ℝ) : Measurable (shiftLikelihood a) := by
  unfold shiftLikelihood
  fun_prop

theorem gaussian_shift_density (a : ℝ) :
    gaussianReal a 1 =
      standardG.withDensity (fun y => ENNReal.ofReal (shiftLikelihood a y)) := by
  have h : (1:NNReal) ≠ 0 := by norm_num
  rw [standardG,gaussianReal_of_var_ne_zero _ h,gaussianReal_of_var_ne_zero _ h,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (shiftLikelihood_meas a).ennreal_ofReal]
  apply withDensity_congr_ae
  apply ae_of_all
  intro y
  rw [Pi.mul_apply,gaussianPDF,gaussianPDF,← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,shiftLikelihood,mul_assoc,
    ← Real.exp_add]
  congr 3
  ring

def signalLikelihood (t y : ℝ) :=
  shiftLikelihood (t*capBiasUnit) y * signWeight t (y - t*capBiasUnit)

theorem signalLikelihood_meas (t : ℝ) : Measurable (signalLikelihood t) :=
  (shiftLikelihood_meas _).mul ((signWeight_meas _).comp (measurable_id.sub_const _))

theorem signalLikelihood_nonneg {t : ℝ} (ht : |t| ≤ 1) (y : ℝ) :
    0 ≤ signalLikelihood t y := mul_nonneg (Real.exp_pos _).le (signWeight_nonneg ht _)

theorem signSignal_density (t : ℝ) :
    signSignal t = standardG.withDensity (fun y => ENNReal.ofReal (signalLikelihood t y)) := by
  let a := t*capBiasUnit
  let w := fun y => signWeight t (y-a)
  have mw : Measurable w := (signWeight_meas t).comp (measurable_id.sub_const _)
  have h : signSignal t =
      (gaussianReal a 1).withDensity (fun y => ENNReal.ofReal (w y)) := by
    have ma : Measurable (fun y : ℝ => y+a) := measurable_id.add_const _
    have e : standardG.map (fun y => y+a) = gaussianReal a 1 := by
      rw [standardG,gaussianReal_map_add_const,zero_add]
    ext s hs
    change ((signBase t).map (fun y => y+a)) s = _
    rw [signBase,Measure.map_apply ma hs,withDensity_apply _ (ma hs),← e,withDensity_apply _ hs,
      ← lintegral_indicator hs,lintegral_map (mw.ennreal_ofReal.indicator hs) ma,
      ← lintegral_indicator (ma hs)]
    apply lintegral_congr
    intro y
    by_cases hy : y+a ∈ s <;> simp [Set.indicator,w,hy]
  rw [h,gaussian_shift_density,
    ← withDensity_mul _ (shiftLikelihood_meas a).ennreal_ofReal mw.ennreal_ofReal]
  apply withDensity_congr_ae
  exact ae_of_all _ fun y => (ENNReal.ofReal_mul (show 0 ≤ shiftLikelihood a y from
    (Real.exp_pos _).le) (q := w y)).symm

theorem signalLikelihood_lp (t : ℝ) : MemLp (signalLikelihood t) 2 standardG := by
  have hm := signalLikelihood_meas t
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  let a := t*capBiasUnit
  have hi := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (2*a)).const_mul
    ((1+|t|)^2 * Real.exp (-a^2))
  apply hi.mono' (hm.pow_const 2).aestronglyMeasurable
  apply ae_of_all
  intro y
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hb : |signWeight t (y-a)| ≤ 1+|t| := by
    obtain ⟨h1,h2⟩ := signWeight_bound (le_refl |t|) (y-a)
    exact abs_le.mpr ⟨by linarith,h2⟩
  have he : (shiftLikelihood a y)^2 = Real.exp (-a^2)*Real.exp (2*a*y) := by
    rw [shiftLikelihood,sq,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  change (shiftLikelihood a y*signWeight t (y-a))^2 ≤ _
  rw [mul_pow,he]
  have h0 : (signWeight t (y-a))^2 ≤ (1+|t|)^2 := sq_le_sq.mpr (hb.trans (le_abs_self _))
  exact (mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ Real.exp (-a^2)*Real.exp (2*a*y))).trans_eq
    (by ring)

end
end V8.RealModel
