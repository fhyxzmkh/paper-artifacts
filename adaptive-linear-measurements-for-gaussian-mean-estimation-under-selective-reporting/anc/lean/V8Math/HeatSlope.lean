import V8Math.AngleHeat

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 240000
namespace V8.RealModel
noncomputable section

variable {f d : ℝ → ℝ}

theorem angleHeat_dz (a t z : ℝ) (fc : Continuous f) (dc : Continuous d)
    (fb : UniformBound f) (db : UniformBound d) (fd : ∀ x, HasDerivAt f (d x) x) :
    HasDerivAt (angleHeat a f t) (Real.cos t * angleHeat a d t z) z := by
  let F := fun r y => f (heatArg a t r y)
  let G := fun r y => Real.cos t * d (heatArg a t r y)
  have bF : UniformBound (Function.uncurry F) := fb.comp (fun p : ℝ × ℝ => heatArg a t p.1 p.2)
  have bG : UniformBound (Function.uncurry G) :=
    (UniformBound.const (Real.cos t)).mul (db.comp (fun p : ℝ × ℝ => heatArg a t p.1 p.2))
  have mF (r) : Measurable (F r) := by unfold F heatArg;fun_prop
  have mG (r) : Measurable (G r) := by unfold G heatArg;fun_prop
  have hd (r y) : HasDerivAt (fun x => F x y) (G r y) r := by
    unfold G
    rw [mul_comm]
    exact (fd _).comp r (heatArg_dz a t r y)
  have h := controlled_deriv (μ := standardG) (F := F) (G := G)
    (.of_bound bF) (.of_bound bG) mF mG hd z
  unfold G at h
  rw [integral_const_mul] at h
  exact h

theorem angleHeat_stein (a t z : ℝ) (u : HeatDatum) :
    (∫ y, y*u.d (heatArg a t z y) ∂standardG) = Real.sin t*a*angleHeat a u.e t z := by
  have hc := u.dc
  have hd (x : ℝ) : HasDerivAt (fun y => u.d (heatArg a t z y))
      (Real.sin t*a*u.e (heatArg a t z x)) x := by
    rw [mul_comm]
    have he : HasDerivAt (heatArg a t z) (Real.sin t*a) x := by
      unfold heatArg
      simpa only [mul_one] using
        (((hasDerivAt_id' x).const_mul (Real.sin t*a)).const_add (Real.cos t*z))
    exact (u.dd _).comp x he
  have h1 := angleHeat_int a t z u.dc u.db
  have h2 := (angleHeat_int a t z u.ec u.eb).const_mul (Real.sin t*a)
  have h3 := (u.db.comp (heatArg a t z)).mul_integrable
    (hc.measurable.comp (by unfold heatArg;fun_prop))
    (standardG_memLp.integrable (by norm_num))
  rw [gaussian_stein h1 h2 h3 hd,integral_const_mul]
  rfl

def angleSlope (a t z y : ℝ) (u : HeatDatum) :=
  u.d (heatArg a t z y)*(-Real.sin t*z+Real.cos t*a*y)

theorem angleSlope_control (a z : ℝ) (u : HeatDatum) :
    ParamControl standardG (fun t y => angleSlope a t z y u) := by
  have hs : UniformBound (fun p : ℝ × ℝ => -Real.sin p.1*z) := by
    have e (p : ℝ × ℝ) : -Real.sin p.1*z = Real.sin p.1*(-z) := by ring
    simp_rw [e]
    exact (bound_sin.comp Prod.fst).mul (UniformBound.const _)
  have hc : UniformBound (fun p : ℝ × ℝ => Real.cos p.1*a) :=
    (bound_cos.comp Prod.fst).mul (UniformBound.const _)
  have hi := ParamControl.of_integrable (standardG_memLp.integrable (by norm_num))
  have hl : ParamControl standardG (fun t y => -Real.sin t*z) := ParamControl.of_bound (F := fun t (_ : ℝ) => -Real.sin t*z) hs
  have hr : ParamControl standardG (fun t y => Real.cos t*a*y) := hi.mul_left (G := fun t (_ : ℝ) => Real.cos t*a) hc
  exact (hl.add hr).mul_left (G := fun t y => u.d (heatArg a t z y)) (u.db.comp (fun p : ℝ × ℝ => heatArg a p.1 z p.2))

theorem angleSlope_integral (a t z : ℝ) (u : HeatDatum) :
    (∫ y, angleSlope a t z y u ∂standardG) =
      Real.sin t*(Real.cos t*a^2*angleHeat a u.e t z - z*angleHeat a u.d t z) := by
  have h1 := angleHeat_int a t z u.dc u.db
  have h2 : Integrable (fun y => y*u.d (heatArg a t z y)) standardG :=
    (u.db.comp (heatArg a t z)).mul_integrable
      (u.dc.measurable.comp (by unfold heatArg;fun_prop))
      (standardG_memLp.integrable (by norm_num))
  have e (y) : angleSlope a t z y u =
      -Real.sin t*z*u.d (heatArg a t z y) + Real.cos t*a*(y*u.d (heatArg a t z y)) := by
    unfold angleSlope
    ring
  simp_rw [e]
  rw [integral_add (h1.const_mul _) (h2.const_mul _),integral_const_mul,integral_const_mul,
    angleHeat_stein]
  unfold angleHeat
  ring

theorem angleHeat_dt (a t z : ℝ) (u : HeatDatum) :
    HasDerivAt (fun r => angleHeat a u.f r z)
      (Real.sin t*(Real.cos t*a^2*angleHeat a u.e t z - z*angleHeat a u.d t z)) t := by
  rw [← angleSlope_integral]
  have hf := u.fc
  have hd := u.dc
  have bF : UniformBound (Function.uncurry (fun r y => u.f (heatArg a r z y))) :=
    u.fb.comp (fun p : ℝ × ℝ => heatArg a p.1 z p.2)
  refine controlled_deriv (μ := standardG) (F := fun r y => u.f (heatArg a r z y))
    (G := fun r y => angleSlope a r z y u) (.of_bound bF) (angleSlope_control a z u) ?_ ?_ ?_ t
  · intro r; unfold heatArg; fun_prop
  · intro r; unfold angleSlope heatArg; fun_prop
  · exact fun r y => (u.fd _).comp r (heatArg_dt a r z y)

end
end V8.RealModel
