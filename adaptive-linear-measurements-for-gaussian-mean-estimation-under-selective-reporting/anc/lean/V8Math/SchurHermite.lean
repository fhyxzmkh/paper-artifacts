import V8Math.SchurPower
import V8Math.UnitTilt

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {U : I → J → ℝ} {d : I → ℝ}

variable {f : I → ℝ → ℝ}

theorem weighted_second {X : Type} [MeasurableSpace X] {P : Measure X}
    {g : I → X → ℝ} (hg : ∀ i, MemLp (g i) 2 P) (w : I → ℝ) :
    (∫ x, (∑ i, w i*g i x)^2 ∂P) =
      ∑ i, ∑ k, w i*w k*∫ x, g i x*g k x ∂P := by
  have he (x : X) : (∑ i, w i*g i x)^2 = ∑ i, ∑ k, w i*w k*(g i x*g k x) := by
    rw [sq,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hi (i k : I) : Integrable (fun x => w i*w k*(g i x*g k x)) P :=
    ((hg i).integrable_mul (hg k)).const_mul _
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun k _ => hi i k)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun k _ => hi i k)]
  exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _

theorem hermite_weighted_series (hu : ∀ i, rowRead (U i) (U i) = 1)
    (hf : ∀ i, MemLp (f i) 2 standardG) (w : I → ℝ) :
    HasSum (fun n => ∑ i, ∑ k, w i*w k*
      (rowRead (U i) (U k)^n * normalCoeff (hf i) n * normalCoeff (hf k) n))
      (∫ x, (∑ i, w i*f i (rowRead (U i) x))^2 ∂gaussianRows J) := by
  have hi (i : I) : MemLp (fun x => f i (rowRead (U i) x)) 2 (gaussianRows J) :=
    (hf i).comp_measurePreserving (unit_axis_preserving (hu i))
  rw [weighted_second hi]
  exact hasSum_sum fun i _ => hasSum_sum fun k _ =>
    (unit_pair_series (hu i) (hu k) (hf i) (hf k)).mul_left _

/-- Weighted form of the conditional Hermite covariance bound. The diagonal
    control d may vary between coordinates. -/
theorem GramBound.hermite (h : GramBound U d) (hu : ∀ i, rowRead (U i) (U i) = 1)
    (hf : ∀ i, MemLp (f i) 2 standardG) (hz : ∀ i, (∫ x, f i x ∂standardG) = 0) (w : I → ℝ) :
    (∫ x, (∑ i, w i*f i (rowRead (U i) x))^2 ∂gaussianRows J) ≤
      ∑ i, d i*w i^2*(∫ x, f i x^2 ∂standardG) := by
  have hs : HasSum (fun n => ∑ i, d i*w i^2*normalCoeff (hf i) n^2)
      (∑ i, d i*w i^2*(∫ x, f i x^2 ∂standardG)) :=
    hasSum_sum fun i _ => (normalCoeff_parseval (hf i)).mul_left _
  refine hasSum_le (fun n => ?_) (hermite_weighted_series hu hf w) hs
  by_cases hn : n=0
  · subst n
    simp [normalCoeff_zero,hz]
  · have hh := h.power hu n (Nat.pos_of_ne_zero hn) (fun i => w i*normalCoeff (hf i) n)
    refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => by ring

end
end V8.RealModel
