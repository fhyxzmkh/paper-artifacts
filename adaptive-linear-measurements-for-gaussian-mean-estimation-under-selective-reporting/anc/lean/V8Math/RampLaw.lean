import V8Math.RampDeficit
import V8Math.ShiftPairLaw

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def millTilt (d z : ℝ) := -millRamp d z
def millSignal (ε d : ℝ) :=
  (shapeLaw ε (millTilt d)).map (fun z => z+ε*millBeta d)
def millDensity (ε d : ℝ) := tiltTranslate (ε*millBeta d) (shapeWeight ε (millTilt d))

theorem millTilt_shape (d : ℝ) : BandShape (millTilt d) := by
  refine ⟨(millRamp_meas d).neg,fun x => ?_,?_⟩
  · rw [millTilt,abs_neg];exact millRamp_bound _ _
  · unfold millTilt
    rw [integral_neg,(millRamp_shape d).zero,neg_zero]

variable {ε d : ℝ}

theorem BandShape.in_band {h : ℝ → ℝ} (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) :
    InBand 0 ε (shapeLaw ε h) :=
  ⟨hh.prob he,_,hh.weightMeas ε,ae_of_all _ (hh.range he.1),rfl⟩

theorem millSignal_band (he : ε ∈ Icc (0:ℝ) 1) (d : ℝ) :
    InBand (ε*millBeta d) ε (millSignal ε d) := by
  simpa only [zero_add,millSignal] using ((millTilt_shape d).in_band he).translate (ε*millBeta d)

theorem millSignal_density (he : ε ∈ Icc (0:ℝ) 1) (d : ℝ) :
    ProjectedDensity id (millSignal ε d) standardG (millDensity ε d) := by
  have h := (shape_density (millTilt_shape d) he).translateReal (ε*millBeta d)
  refine ⟨h.1,h.2.1,?_⟩
  rw [Measure.map_id]
  exact h.2.2

theorem millDensity_formula (ε d z : ℝ) :
    millDensity ε d (z+ε*millBeta d) =
    exp (ε*millBeta d*(z+ε*millBeta d)-(ε*millBeta d)^2/2) * (1-ε*millRamp d z) := by
  simp [millDensity,tiltTranslate,shiftLikelihood,shapeWeight,millTilt,sub_eq_add_neg]

theorem millTilt_mean (he : ε ∈ Icc (0:ℝ) 1) (d : ℝ) :
    (∫ z, z ∂shapeLaw ε (millTilt d)) = -(ε * millBeta d) := by
  have ht : Integrable (fun z => z) standardG := standardG_memLp.integrable (by norm_num)
  rw [(millTilt_shape d).expect he ht,integral_id_gaussianReal,zero_add]
  simp only [millTilt,mul_neg,integral_neg,millBeta]

theorem millTilt_second (he : ε ∈ Icc (0:ℝ) 1) (d : ℝ) :
    (∫ z, z^2 ∂shapeLaw ε (millTilt d)) = 1 := by
  have h : (∫ z, z^2*millTilt d z ∂standardG) = 0 :=
    normal_odd_mean (fun x => by simp [millTilt,millRamp_odd])
  rw [(millTilt_shape d).expect he standardG_memLp.integrable_sq,h,standardG_second,mul_zero,add_zero]

theorem millSignal_mean (he : ε ∈ Icc (0:ℝ) 1) (d : ℝ) :
    (∫ z, z ∂millSignal ε d) = 0 := by
  let _ := (millTilt_shape d).prob he
  have hi := ((millTilt_shape d).lp he).integrable (by norm_num)
  rw [millSignal,integral_map (φ := fun y : ℝ => y+ε*millBeta d) (f := fun y => y)
    (by fun_prop) (by fun_prop),integral_add hi (integrable_const _),
    millTilt_mean he,integral_const,probReal_univ,one_smul,neg_add_cancel]

theorem millSignal_second (he : ε ∈ Icc (0:ℝ) 1) (d : ℝ) :
    (∫ z, z^2 ∂millSignal ε d) = 1-(ε*millBeta d)^2 := by
  let _ := (millTilt_shape d).prob he
  have hi := (millTilt_shape d).lp he
  have h₂ := (hi.integrable (by norm_num)).const_mul (2*(ε*millBeta d))
  rw [millSignal,integral_map (φ := fun y : ℝ => y+ε*millBeta d) (f := fun y => y^2)
    (by fun_prop) (by fun_prop)]
  have e (z : ℝ) : (z+ε*millBeta d)^2 = z^2 + 2*(ε*millBeta d)*z + (ε*millBeta d)^2 := by ring
  simp_rw [e]
  have hs : Integrable (fun z : ℝ => z^2 + 2*(ε*millBeta d)*z) (shapeLaw ε (millTilt d)) :=
    hi.integrable_sq.add h₂
  rw [integral_add hs (integrable_const _),integral_add hi.integrable_sq h₂,integral_const_mul,
    millTilt_second he,millTilt_mean he,integral_const,probReal_univ,one_smul]
  ring

end
end V8.RealModel
