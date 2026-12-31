import V8Math.OUField

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ} (B : Fin n → I → ℝ) (u : I → HeatDatum)

theorem ouDensity_space (t : ℝ) (x : I → ℝ) (i : I) (s : ℝ) :
    HasDerivAt (fun a : ℝ => ouDensity B u t (x+a • unitRow i))
      (Real.cos t * spanAverage B (ouFieldMass B u t i) (x+s • unitRow i)) s := by
  let R := fun a : ℝ => redraw B (x+a • unitRow i)
  let F := fun a y => ouValue u t (R a y)
  let D := fun a y => Real.cos t * ouFieldMass B u t i (R a y)
  have mF (a : ℝ) : Measurable (F a) :=
    (ouValue_meas u t).comp (redraw_fixed_meas _ _)
  have mD (a : ℝ) : Measurable (D a) :=
    ((ouFieldMass_meas B u t i).comp (redraw_fixed_meas _ _)).const_mul _
  have bF : UniformBound (Function.uncurry F) :=
    (ouValue_bdd u t).comp (Function.uncurry R)
  have bD : UniformBound (Function.uncurry D) :=
    (UniformBound.const _).mul ((ouFieldMass_bdd B u t i).comp (Function.uncurry R))
  have hd (a : ℝ) (y : I → ℝ) : HasDerivAt (fun b => F b y) (D a y) a := by
    simp only [F,D,R,ouFieldMass,ouField_test,redraw_direction]
    rw [mul_left_comm (Real.cos t)]
    exact ouValue_direction u t _ _ _
  have h := controlled_deriv (μ := gaussianRows I) (F := F) (G := D) (.of_bound bF)
    (.of_bound bD) mF mD hd s
  unfold D at h
  rw [integral_const_mul] at h
  exact h

theorem ouDensity_axis (t : ℝ) (i : I) :
    AxisTest i t (fun x => Real.log (ouDensity B u t x)) (fun x => ouSeen B u t x i) := by
  refine ⟨(ouDensity_meas B u t).log,ouSeen_meas B u t i,
    (ouLog_bound B u).comp (fun x => (t,x)),ouSeen_bdd B u t i,?_⟩
  intro x s
  rw [ouSeen,← mul_div_assoc]
  exact (ouDensity_space B u t x i s).log (ouDensity_pos _ _ _ _).ne'

theorem ouSeen_null (t : ℝ) (x y : I → ℝ) :
    rowRead (ouSeen B u t x) (residualMap B y) = 0 := by
  let v := residualMap B y
  have hi (i : I) (_ : i ∈ Finset.univ) :
      Integrable (fun z => ouFieldMass B u t i (redraw B x z) * v i) (gaussianRows I) :=
    (((ouFieldMass_bdd B u t i).comp (redraw B x)).integrable
      ((ouFieldMass_meas B u t i).comp (redraw_fixed_meas B x))).mul_const _
  change (∑ i, ouSeen B u t x i*v i) = _
  simp only [ouSeen,spanAverage,div_mul_eq_mul_div,← Finset.sum_div,← integral_mul_const]
  rw [← integral_finsetSum _ hi]
  have hh (z : I → ℝ) : ∑ i, ouFieldMass B u t i (redraw B x z)*v i = 0 := by
    simp only [ouFieldMass,mul_assoc,← Finset.mul_sum]
    change ouValue u t _ * rowRead (pathProjection B _) (residualMap B y) = _
    rw [pathProjection_symm,pathProjection_null]
    simp [rowRead]
  simp only [hh,integral_zero,zero_div]

theorem ouScore_seen (t : ℝ) (x : I → ℝ) :
    rowRead (ouScore u t x) (ouSeen B u t x) = rowRead (ouField B u t x) (ouSeen B u t x) := by
  rw [ouField,pathProjection,rowRead_sub,rowRead_symm (residualMap B _),
    ouSeen_null,sub_zero]

end
end V8.RealModel
