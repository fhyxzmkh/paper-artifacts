import V8Math.OUWeak
import V8Math.ProjectionAverage

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ} (B : Fin n → I → ℝ) (u : I → HeatDatum)

def ouDensity (t : ℝ) := spanAverage B (ouValue u t)
def ouRate (t : ℝ) := spanAverage B (ouSpeed u t)
def ouEntropy (t : ℝ) :=
  ∫ x, ouDensity B u t x * Real.log (ouDensity B u t x) ∂gaussianRows I

theorem ouDensity_meas (t : ℝ) : Measurable (ouDensity B u t) :=
  spanAverage_meas B (ouValue_meas u t)

theorem ouDensity_lower (t : ℝ) (x : I → ℝ) : ouFloor u ≤ ouDensity B u t x :=
  spanAverage_lower B (ouValue_meas u t) (ouValue_bdd u t) (ouValue_lower u t) x

theorem ouDensity_pos (t : ℝ) (x : I → ℝ) : 0 < ouDensity B u t x :=
  (ouFloor_pos u).trans_le (ouDensity_lower B u t x)

theorem ouDensity_bound : UniformBound (Function.uncurry (ouDensity B u)) := by
  obtain ⟨M,hM,h⟩ := ouValue_bound u
  refine ⟨M,hM,fun p => ?_⟩
  have h₁ (y) : ouValue u p.1 (redraw B p.2 y) ≤ M :=
    (le_abs_self _).trans (h (p.1,redraw B p.2 y))
  have hi : Integrable (fun y => ouValue u p.1 (redraw B p.2 y)) (gaussianRows I) :=
    ((ouValue_bdd u p.1).comp _).integrable ((ouValue_meas _ _).comp (redraw_fixed_meas B _))
  rw [Function.uncurry_apply_pair,abs_of_pos (ouDensity_pos _ _ _ _)]
  exact (integral_mono hi (integrable_const M) h₁).trans_eq (by simp)

theorem ouLog_bound : UniformBound (fun p : ℝ × (I → ℝ) => Real.log (ouDensity B u p.1 p.2)) :=
  (ouDensity_bound B u).log (ouFloor_pos u) fun p => ouDensity_lower B u p.1 p.2

theorem ouRate_meas (t : ℝ) : Measurable (ouRate B u t) := spanAverage_meas B (ouSpeed_meas u t)

theorem ouSpeed_int (t : ℝ) : Integrable (ouSpeed u t) (gaussianRows I) :=
  (ouSpeed_control u).integrable _ (ouSpeed_meas u t)

theorem ouRate_int (t : ℝ) : Integrable (ouRate B u t) (gaussianRows I) :=
  (spanAverage_integral B (ouSpeed_meas u t) (ouSpeed_int u t)).1

theorem ouSpeed_zero (t : ℝ) : (∫ x, ouSpeed u t x ∂gaussianRows I) = 0 := by
  simp_rw [ouSpeed_sum u t]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (frameBalance_integral unitRow u i t).1)]
  simp only [fun i => (frameBalance_integral unitRow u i t).2,Finset.sum_const_zero,mul_zero]

theorem ouRate_zero (t : ℝ) : (∫ x, ouRate B u t x ∂gaussianRows I) = 0 :=
  (spanAverage_integral B (ouSpeed_meas u t) (ouSpeed_int u t)).2.trans (ouSpeed_zero u t)

theorem ouRate_test (t : ℝ) :
    (∫ x, ouRate B u t x*Real.log (ouDensity B u t x) ∂gaussianRows I) =
    (∫ x, ouSpeed u t x*Real.log (ouDensity B u t x) ∂gaussianRows I) := by
  apply spanAverage_test B (ouSpeed_meas u t) (ouSpeed_int u t)
    (ouDensity_meas B u t).log ((ouLog_bound B u).comp (fun x => (t,x)))
  intro x y
  exact congrArg Real.log (spanAverage_visible B _ x y)

end
end V8.RealModel
