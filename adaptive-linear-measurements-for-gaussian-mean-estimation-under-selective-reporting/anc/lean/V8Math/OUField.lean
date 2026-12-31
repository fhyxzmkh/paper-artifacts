import V8Math.OUProjected

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ} (B : Fin n → I → ℝ) (u : I → HeatDatum)

theorem pathProjection_coord (i : I) (x : I → ℝ) :
    pathProjection B x i = rowRead (pathProjection B (unitRow i)) x := by
  rw [pathProjection,Pi.sub_apply,(residualMap_spec B).coord,pathProjection,rowRead_sub,rowRead_unit]

theorem pathProjection_symm (x y : I → ℝ) :
    rowRead (pathProjection B x) y = rowRead x (pathProjection B y) := by
  rw [pathProjection,pathProjection,rowRead_sub,rowRead_snd_sub,(residualMap_spec B).symmetric]

theorem pathProjection_null (v : I → ℝ) :
    pathProjection B (residualMap B v) = 0 := by
  rw [pathProjection,(residualMap_spec B).idempotent,sub_self]

theorem redraw_direction (x v y : I → ℝ) (a : ℝ) :
    redraw B (x+a • v) y = redraw B x y+a • pathProjection B v := by
  rw [redraw,redraw,pathProjection,sub_add_eq_sub_sub,(residualMap_spec B).sub,
    (residualMap_spec B).scale,smul_sub]
  abel

def ouField (t : ℝ) (x : I → ℝ) := pathProjection B (ouScore u t x)
def ouFieldMass (t : ℝ) (i : I) (x : I → ℝ) := ouValue u t x*ouField B u t x i
def ouSeen (t : ℝ) (x : I → ℝ) (i : I) :=
  spanAverage B (ouFieldMass B u t i) x / ouDensity B u t x

theorem ouField_test (t : ℝ) (i : I) (x : I → ℝ) :
    ouField B u t x i = rowRead (ouScore u t x) (pathProjection B (unitRow i)) := by
  rw [ouField,pathProjection_coord,rowRead_symm]

theorem ouField_meas (t : ℝ) (i : I) : Measurable (fun x => ouField B u t x i) := by
  simp_rw [ouField_test,rowRead]
  exact Finset.measurable_sum _ fun k _ => (ouScore_meas u t k).mul_const _

theorem ouField_bdd (t : ℝ) (i : I) : UniformBound (fun x => ouField B u t x i) := by
  simp_rw [ouField_test,rowRead]
  exact UniformBound.sum (u := fun k x => ouScore u t x k * pathProjection B (unitRow i) k)
    fun k => (ouScore_bdd u t k).mul (UniformBound.const _)

theorem ouFieldMass_meas (t : ℝ) (i : I) : Measurable (ouFieldMass B u t i) :=
  (ouValue_meas u t).mul (ouField_meas B u t i)

theorem ouFieldMass_bdd (t : ℝ) (i : I) : UniformBound (ouFieldMass B u t i) :=
  (ouValue_bdd u t).mul (ouField_bdd B u t i)

theorem ouSeen_meas (t : ℝ) (i : I) : Measurable (fun x => ouSeen B u t x i) :=
  (spanAverage_meas B (ouFieldMass_meas B u t i)).div (ouDensity_meas B u t)

theorem ouSeen_bdd (t : ℝ) (i : I) : UniformBound (fun x => ouSeen B u t x i) :=
  (spanAverage_bound B (ouFieldMass_bdd B u t i)).div (ouFloor_pos u) (ouDensity_lower B u t)

theorem ouSeen_visible (t : ℝ) (i : I) : Visible B (fun x => ouSeen B u t x i) := by
  intro x y
  simp only [ouSeen,ouDensity,spanAverage_visible B _ x y]

end
end V8.RealModel
