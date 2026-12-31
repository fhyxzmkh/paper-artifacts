import V8Math.ParamControl

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def heatArg (a t z y : ℝ) := Real.cos t * z + Real.sin t * a * y
def angleHeat (a : ℝ) (f : ℝ → ℝ) (t z : ℝ) := ∫ y, f (heatArg a t z y) ∂standardG

structure HeatDatum where
  f : ℝ → ℝ
  d : ℝ → ℝ
  e : ℝ → ℝ
  fc : Continuous f
  dc : Continuous d
  ec : Continuous e
  fd : ∀ x, HasDerivAt f (d x) x
  dd : ∀ x, HasDerivAt d (e x) x
  fb : UniformBound f
  db : UniformBound d
  eb : UniformBound e
  m : ℝ
  mp : 0 < m
  lower : ∀ x, m ≤ f x

variable {f : ℝ → ℝ}

theorem heatArg_dz (a t z y : ℝ) :
    HasDerivAt (fun x => heatArg a t x y) (Real.cos t) z := by
  simpa only [heatArg,mul_one] using
    (((hasDerivAt_id' z).const_mul (Real.cos t)).add_const (Real.sin t*a*y))

theorem heatArg_dt (a t z y : ℝ) :
    HasDerivAt (fun r => heatArg a r z y) (-Real.sin t*z+Real.cos t*a*y) t :=
  ((Real.hasDerivAt_cos t).mul_const z).add (((Real.hasDerivAt_sin t).mul_const a).mul_const y)

theorem angleHeat_int (a t z : ℝ) (hc : Continuous f) (hb : UniformBound f) :
    Integrable (fun y => f (heatArg a t z y)) standardG :=
  (hb.comp (heatArg a t z)).integrable (hc.measurable.comp (by unfold heatArg;fun_prop))

theorem angleHeat_cont (a : ℝ) (hc : Continuous f) (hb : UniformBound f) :
    Continuous (Function.uncurry (angleHeat a f)) := by
  obtain ⟨M,_,h⟩ := hb
  exact continuous_of_dominated (F := fun p : ℝ × ℝ => fun y => f (heatArg a p.1 p.2 y))
    (μ := standardG) (fun p => (hc.comp (by unfold heatArg; fun_prop)).aestronglyMeasurable)
    (fun p => ae_of_all _ fun _ => h _) (integrable_const M)
    (ae_of_all _ fun _ => hc.comp (by unfold heatArg;fun_prop))

theorem angleHeat_bound (a : ℝ) (hb : UniformBound f) :
    UniformBound (Function.uncurry (angleHeat a f)) := by
  obtain ⟨M,hM,h⟩ := hb
  refine ⟨M,hM,fun p => ?_⟩
  change |∫ y, f (heatArg a p.1 p.2 y) ∂standardG| ≤ _
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun y => h _)).trans ?_
  simp

theorem angleHeat_lower (a : ℝ) (u : HeatDatum) (t z : ℝ) :
    u.m ≤ angleHeat a u.f t z := by
  have hi := integral_mono (integrable_const u.m) (angleHeat_int a t z u.fc u.fb)
    (fun _ => u.lower _)
  rwa [integral_const,probReal_univ,one_smul] at hi

theorem angleHeat_zero (a : ℝ) (f : ℝ → ℝ) (z : ℝ) : angleHeat a f 0 z = f z := by
  simp [angleHeat,heatArg]

theorem angleHeat_final (a : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    angleHeat a f (π/2) z = ∫ y, f (a*y) ∂standardG := by
  simp [angleHeat,heatArg]

end
end V8.RealModel
