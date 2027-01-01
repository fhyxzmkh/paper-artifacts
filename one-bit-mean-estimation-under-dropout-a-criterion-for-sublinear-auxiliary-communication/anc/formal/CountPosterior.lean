import TestScores
import ResidualTest
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 1300000
variable {ι U : Type*} [Fintype ι] [MeasurableSpace U]

/-- One atom of the observed count vector. The shared design, roster,
    locations and steps have been fixed. The hidden branch is part of U. -/
def countAtom (c : ι → U → ℕ) (k : ι → ℕ) :=
  {x : ι → U | ∀ i, c i (x i) = k i}

omit [Fintype ι] [MeasurableSpace U] in
theorem count_rectangle (c : ι → U → ℕ) (k : ι → ℕ) :
    countAtom c k = Set.univ.pi (fun i => {x | c i x = k i}) := by
  ext x
  simp [countAtom,Set.mem_pi]

variable (μ : ι → Measure U) [∀ i, IsProbabilityMeasure (μ i)]
    (c : ι → U → ℕ) (k : ι → ℕ)

theorem positive_marginals (pos : Measure.pi μ (countAtom c k) ≠ 0) :
    ∀ i, μ i {x | c i x = k i} ≠ 0 := by
  rw [count_rectangle,Measure.pi_pi] at pos
  intro i
  exact (prod_ne_zero_iff.mp pos) i (mem_univ i)

theorem count_factorization (pos : Measure.pi μ (countAtom c k) ≠ 0) :
    cond (Measure.pi μ) (countAtom c k) =
    Measure.pi (fun i => cond (μ i) {x | c i x = k i}) := by
  let s := fun i => {x | c i x = k i}
  have hp := positive_marginals μ c k pos
  let prob : ∀ i, IsProbabilityMeasure (cond (μ i) (s i)) :=
    fun i => cond_isProbabilityMeasure (hp i)
  rw [count_rectangle]
  change cond (Measure.pi μ) (Set.univ.pi s) = Measure.pi (fun i => cond (μ i) (s i))
  symm
  apply Measure.pi_eq
  intro t ht
  unfold ProbabilityTheory.cond
  rw [Measure.pi_pi,Measure.restrict_pi_pi,smul_apply,smul_eq_mul,Measure.pi_pi,
    ENNReal.prod_inv_distrib (fun i _ j _ _ => Or.inl (hp i)),← prod_mul_distrib]
  simp only [smul_apply,smul_eq_mul,s]

theorem tests_after_counts (pos : Measure.pi μ (countAtom c k) ≠ 0)
    (T : ι → U → ℝ) (hm : ∀ i, Measurable (T i)) :
    iIndepFun (fun i (x : ι → U) => T i (x i)) (cond (Measure.pi μ) (countAtom c k)) := by
  let prob : ∀ i, IsProbabilityMeasure (cond (μ i) {x | c i x = k i}) :=
    fun i => cond_isProbabilityMeasure (positive_marginals μ c k pos i)
  rw [count_factorization μ c k pos]
  exact iIndepFun_pi (X := T) (fun i => (hm i).aemeasurable)

def countMean (ρ : Measure U) (n : U → ℕ) (T : U → ℝ) (r : ℕ) :=
  (∫ u in {u | n u = r}, T u ∂ρ) / ρ.real {u | n u = r}

theorem projected_column (pos : Measure.pi μ (countAtom c k) ≠ 0)
    (i : ι) (T : U → ℝ) (ht : Measurable T) :
    (∫ x, T (x i) ∂cond (Measure.pi μ) (countAtom c k)) =
    countMean (μ i) (c i) T (k i) := by
  let ν := fun j => cond (μ j) {u | c j u = k j}
  let prob : ∀ j, IsProbabilityMeasure (ν j) :=
    fun j => cond_isProbabilityMeasure (positive_marginals μ c k pos j)
  rw [count_factorization μ c k pos]
  have hh := integral_map (μ:=Measure.pi ν) (measurable_pi_apply i).aemeasurable
    ht.aestronglyMeasurable
  rw [(measurePreserving_eval ν i).map_eq] at hh
  refine hh.symm.trans ?_
  unfold ν ProbabilityTheory.cond countMean
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,Measure.real,div_eq_inv_mul]

theorem projected_square (ρ : Measure U) [IsProbabilityMeasure ρ]
    (n : U → ℕ) (T : U → ℝ) (m : ℕ) (hn : Measurable n)
    (bd : ∀ u, n u ≤ m) :
    (∫ u, countMean ρ n T (n u) ^ 2 ∂ρ) =
    ∑ r ∈ range (m+1), ρ.real {u | n u = r} * countMean ρ n T r ^ 2 := by
  let a := fun r => {u | n u = r}
  have ma (r : ℕ) : MeasurableSet (a r) := hn (measurableSet_singleton r)
  let g := fun r => (a r).indicator (fun _ => countMean ρ n T r ^ 2)
  have hi (r : ℕ) (_ : r ∈ range (m+1)) : Integrable (g r) ρ :=
    (integrable_const _).indicator (ma r)
  have h (u : U) : countMean ρ n T (n u) ^ 2 = ∑ r ∈ range (m+1), g r u := by
    rw [sum_eq_single_of_mem (n u) (mem_range.mpr (Nat.lt_succ_of_le (bd u)))]
    · simp [g,a]
    · intro r _ hr
      simp [g,a,Ne.symm hr]
  simp_rw [h]
  rw [integral_finsetSum _ hi]
  apply sum_congr rfl
  intro r _
  unfold g
  rw [integral_indicator (ma r),setIntegral_const,smul_eq_mul]

/-- At a true count atom the conditional mean is the same one-column
    lookup table, even though the decoder may later use all columns. -/
theorem column_mass {d δ t C b : ℝ} (i : ι) (T : U → ℝ)
    (slice : CountSlice d δ t C b) (hn : Measurable (c i))
    (bd : ∀ u, c i u ≤ slice.xs.length)
    (mass : ∀ r, r ≤ slice.xs.length → slice.π r = (μ i).real {u | c i u = r})
    (signed : ∀ r, r ≤ slice.xs.length → slice.Δ r = ∫ u in {u | c i u = r}, T u ∂μ i) :
    (∫ x : ι → U, countMean (μ i) (c i) T (c i (x i)) ^ 2 ∂Measure.pi μ) =
    residualMass slice := by
  have hh : Measurable (fun u => countMean (μ i) (c i) T (c i u) ^ 2) :=
    (measurable_of_countable (f:=fun r => countMean (μ i) (c i) T r ^ 2)).comp hn
  have e := integral_map (μ:=Measure.pi μ) (measurable_pi_apply i).aemeasurable
    hh.aestronglyMeasurable
  rw [(measurePreserving_eval μ i).map_eq,projected_square _ _ _ _ hn bd] at e
  refine e.symm.trans ?_
  unfold residualMass countMean
  apply sum_congr rfl
  intro r hr
  have h := Nat.le_of_lt_succ (mem_range.mp hr)
  rw [mass r h,signed r h]

end Dropout

#print axioms Dropout.count_rectangle
#print axioms Dropout.positive_marginals
#print axioms Dropout.count_factorization
#print axioms Dropout.tests_after_counts
#print axioms Dropout.projected_column
#print axioms Dropout.projected_square
#print axioms Dropout.column_mass
