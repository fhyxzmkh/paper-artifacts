import V8Math.MarkCost
import V8Math.SchurProjection

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {K : Type} [Fintype K] {R : K → ℝ} {H : K → ℝ → ℝ} {l : ℕ}

/-- A finite list of disjoint perturbations, on standardized latent coordinates. -/
structure RangeFamily (R : K → ℝ) (H : K → ℝ → ℝ) : Prop where
  large : ∀ k, 2 ≤ R k
  meas : ∀ k, Measurable (H k)
  lp : ∀ k, MemLp (H k) 2 standardG
  support : ∀ k, InRange (R k) (H k)
  disjoint : ∀ u j k, j ≠ k → H j u * H k u = 0

def rangePart (H : K → ℝ → ℝ) (S : Finset K) (u : ℝ) := ∑ k ∈ S, H k u
def rangeBudget (l : ℕ) (R : K → ℝ) (H : K → ℝ → ℝ) :=
  ∑ k, roundWeight l (R k) * priorEnergy (H k)

namespace RangeFamily
omit [Fintype K] in
theorem part_square (h : RangeFamily R H) (S : Finset K) (u : ℝ) :
    rangePart H S u ^ 2 = ∑ k ∈ S, H k u ^ 2 := by
  classical
  rw [rangePart,sq,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_eq_single_of_mem k hk (fun j _ hj => h.disjoint u k j hj.symm),sq]

omit [Fintype K] in
theorem part_meas (h : RangeFamily R H) (S : Finset K) : Measurable (rangePart H S) :=
  Finset.measurable_sum S (fun k _ => h.meas k)

omit [Fintype K] in
theorem part_lp (h : RangeFamily R H) (S : Finset K) : MemLp (rangePart H S) 2 standardG :=
  memLp_finsetSum S (fun k _ => h.lp k)

omit [Fintype K] in
theorem part_energy (h : RangeFamily R H) (S : Finset K) :
    priorEnergy (rangePart H S) = ∑ k ∈ S, priorEnergy (H k) := by
  unfold priorEnergy
  simp_rw [h.part_square]
  exact integral_finsetSum _ fun k _ => (h.lp k).integrable_sq

theorem total_budget (h : RangeFamily R H) (l : ℕ) (S : Finset K) :
    (∑ k ∈ S, roundWeight l (R k)*priorEnergy (H k)) ≤ rangeBudget l R H := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
  intro i _ _
  exact mul_nonneg (zero_le_one.trans (roundWeight_one l (by linarith [h.large i])))
    (priorEnergy_nonneg _)

theorem prior_budget (h : RangeFamily R H) (l : ℕ) (S : Finset K) :
    priorEnergy (rangePart H S) ≤ rangeBudget l R H := by
  rw [h.part_energy]
  refine le_trans ?_ (h.total_budget l S)
  exact Finset.sum_le_sum fun i _ => le_mul_of_one_le_left (priorEnergy_nonneg _)
    (roundWeight_one _ (by linarith [h.large i]))

theorem budget_nonneg (h : RangeFamily R H) (l : ℕ) : 0 ≤ rangeBudget l R H :=
  (priorEnergy_nonneg _).trans (h.prior_budget l ∅)

omit [Fintype K] in
theorem marked_square (h : RangeFamily R H) (S : Finset K) (u : ℝ) :
    centerAtG (rangePart H S) u ^ 2 ≤ 2*∑ k ∈ S, markWeight (H k) u := by
  have hh := integral_nonneg (μ := standardG) (fun x => sq_nonneg (centerAtG (rangePart H S) x))
  rw [centerAtG_variance (h.part_lp S)] at hh
  change 0 ≤ priorEnergy (rangePart H S) - _ at hh
  rw [h.part_energy S] at hh
  have hx := h.part_square S u
  simp only [centerAtG,markWeight,Finset.sum_add_distrib]
  nlinarith [sq_nonneg (rangePart H S u + ∫ x, rangePart H S x ∂standardG)]

end RangeFamily

end
end V8.RealModel
