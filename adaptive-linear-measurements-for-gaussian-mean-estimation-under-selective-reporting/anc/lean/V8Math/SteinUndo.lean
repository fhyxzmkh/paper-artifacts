import V8Math.SteinFactor

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem ProjectedDensity.expect_int {X : Type} [MeasurableSpace X] {P : Measure X}
    {T : X → X} {L g : X → ℝ} (h : ProjectedDensity T P P L) (mt : Measurable T)
    (mg : Measurable g) :
    Integrable (fun x => g (T x)) P ↔ Integrable (fun x => g x*L x) P := by
  change Integrable (g ∘ T) P ↔ _
  rw [← integrable_map_measure mg.aestronglyMeasurable mt.aemeasurable,h.2.2,
    integrable_withDensity_iff h.1.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun x => ENNReal.toReal_ofReal (h.2.1 x)]

variable {I J : Type} [Fintype I] [Fintype J] {B : J → I → ℝ}

def undoShift (u : J → ℝ) (a : ℝ) (g : (J → ℝ) → ℝ) (z : J → ℝ) :=
  g (z-a • u) * exp (a*rowRead u (z-a • u)+a^2*rowRead u u/2)

theorem undoShift_meas (u : J → ℝ) (a : ℝ) {g : (J → ℝ) → ℝ} (mg : Measurable g) :
    Measurable (undoShift u a g) :=
  (mg.comp (measurable_id'.sub_const _)).mul
    ((((rowRead_meas u).comp (measurable_id'.sub_const _)).const_mul a).add_const _).exp

theorem orth_mix_read (ho : OrthoRows B) (u : J → ℝ) : observeRows B (rowMix B u) = u := by
  classical
  ext j
  rw [observeRows,rowRead_symm,rowRead_mix]
  unfold OrthoRows at ho
  simp [rowRead,ho]

theorem orth_mix_norm (ho : OrthoRows B) (u : J → ℝ) :
    rowRead (rowMix B u) (rowMix B u) = rowRead u u := by
  rw [rowRead_mix]
  exact congrArg (rowRead u) (orth_mix_read ho u)


theorem RampField.undo_factor (r : RampField I) (ho : OrthoRows B) (d : ℝ) (u : J → ℝ)
    (a : ℝ) (g : (J → ℝ) → ℝ) (x : I → ℝ) :
    g (observeRows B x)*exp (a*rowRead u (observeRows B x)+a^2*rowRead u u/2)*
        r.shift d (-(a • rowMix B u)) x =
      g (observeRows B x)*r.relative d (rowMix B u) a x := by
  rw [r.shift_factor,orth_mix_norm ho,rowRead_mix]
  change g _*exp (a*rowRead u (observeRows B x)+a^2*rowRead u u/2)*
      (r.relative d (rowMix B u) a x*exp (-(a*rowRead u (observeRows B x))-a^2*rowRead u u/2)) = _
  rw [show -(a*rowRead u (observeRows B x))-a^2*rowRead u u/2 =
    -(a*rowRead u (observeRows B x)+a^2*rowRead u u/2) by ring,Real.exp_neg]
  field_simp

end
end V8.RealModel
