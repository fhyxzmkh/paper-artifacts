import V8Math.MeasurableTransition
import V8Math.ListSimulation
import V8Math.RotatedScore

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I]

theorem rowRead_meas (a : I → ℝ) : Measurable (rowRead a) := by
  unfold rowRead
  fun_prop

theorem rowRead_law (a : I → ℝ) :
    (gaussianRows I).map (rowRead a) = standardG.map (fun z => normRow a*z) := by
  by_cases ha : a = 0
  · subst a
    have hz : rowRead (0 : I → ℝ) = fun _ => 0 := by funext x; simp [rowRead]
    simp [hz,normRow,Measure.map_const]
  · rw [map_before_preserving (unit_axis_preserving (axisOf_unit ha))
      (measurable_id'.const_mul (normRow a))]
    congr 1
    funext x
    exact (congrArg (fun b => rowRead b x) (axisOf_recover a).symm).trans (rowRead_scale _ _ _)

theorem read_refresh_perp {a b : I → ℝ} (ho : rowRead b a = 0) (p : (I → ℝ) × ℝ) :
    rowRead b (refreshAxis (axisOf a) p) = rowRead b p.1 := by
  rw [refreshAxis,rowRead_line,removeAxis,rowRead_snd_sub,rowRead_snd_scale,
    axisOf,rowRead_snd_scale,ho]
  ring

theorem read_refresh_axis {a : I → ℝ} (ha : a ≠ 0) (p : (I → ℝ) × ℝ) :
    rowRead a (refreshAxis (axisOf a) p) = normRow a*p.2 := by
  conv_lhs => arg 1;rw [← axisOf_recover a]
  rw [rowRead_scale,refreshAxis_read (axisOf_unit ha)]

theorem orthogonal_pair_law {a b : I → ℝ} (ha : a ≠ 0) (ho : rowRead b a = 0) :
    (gaussianRows I).map (fun x => (rowRead a x,rowRead b x)) =
      planeG.map (fun p => (normRow a*p.1,normRow b*p.2)) := by
  let F := fun p : ℝ × ℝ => (normRow a*p.2,p.1)
  have hm : Measurable F := by unfold F;fun_prop
  have m₁ : Measurable (fun x => (rowRead a x,rowRead b x)) :=
    (rowRead_meas a).prodMk (rowRead_meas b)
  have hp := refreshAxis_preserving (axisOf_unit ha)
  have hq := (MeasurePreserving.mk (μa := gaussianRows I) (rowRead_meas b) (rowRead_law b)).prod
    (MeasurePreserving.id standardG)
  have hr := (MeasurePreserving.mk (μa := standardG) (measurable_id'.const_mul (normRow b))
    rfl).prod (MeasurePreserving.id standardG)
  have hv := hr.comp (Measure.measurePreserving_swap (μ := standardG) (ν := standardG))
  have eq : (fun x => (rowRead a x,rowRead b x)) ∘ refreshAxis (axisOf a) =
      F ∘ Prod.map (rowRead b) id := by
    funext p
    simp only [Function.comp_apply,read_refresh_axis ha,read_refresh_perp ho]
    rfl
  rw [map_before_preserving hp m₁,eq,← map_before_preserving hq hm,
    map_before_preserving hv hm]
  rfl

end
end V8.RealModel
