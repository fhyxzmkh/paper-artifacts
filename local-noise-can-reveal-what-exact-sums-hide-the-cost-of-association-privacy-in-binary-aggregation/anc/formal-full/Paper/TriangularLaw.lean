import Paper.TriangularSymmetric
import Mathlib.MeasureTheory.Measure.LevyConvergence

open Filter Topology MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace Paper

section FiniteMeasure

variable {α E : Type*} [Fintype α] [MeasurableSpace E]

private noncomputable def finiteWeightedMeasure (p : α → ℝ) (X : α → E) : Measure E :=
  ∑ i, ENNReal.ofReal (p i) • Measure.dirac (X i)

noncomputable def finiteWeightedProbability (p : α → ℝ) (X : α → E)
    (hp : ∀ i, 0 ≤ p i) (hpm : ∑ i, p i = 1) : ProbabilityMeasure E :=
  ⟨finiteWeightedMeasure p X, ⟨by
    classical
    change (∑ i, ENNReal.ofReal (p i) • Measure.dirac (X i)) Set.univ = 1
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    have hSum (s : Finset α) : (∑ i ∈ s, ENNReal.ofReal (p i)) = ENNReal.ofReal (∑ i ∈ s, p i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, ENNReal.ofReal_add (hp i)]
        exact Finset.sum_nonneg fun j _ => hp j
    rw [hSum, hpm, ENNReal.ofReal_one]⟩⟩

open scoped Classical in
theorem finiteWeightedProbability_apply (p : α → ℝ) (X : α → E)
    (hp : ∀ i, 0 ≤ p i) (hpm : ∑ i, p i = 1) {s : Set E} (hs : MeasurableSet s) :
    (finiteWeightedProbability p X hp hpm : Measure E) s =
      ∑ y, if X y ∈ s then ENNReal.ofReal (p y) else 0 := by
  classical
  change ((∑ y, ENNReal.ofReal (p y) • Measure.dirac (X y)) : Measure E) s = _
  rw [FunLike.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro y _
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  by_cases h : X y ∈ s <;> simp [Set.indicator, h]

theorem finiteWeightedProbability_charFun [MeasurableSingletonClass E] [Inner ℝ E]
    (p : α → ℝ) (X : α → E) (hp : ∀ i, 0 ≤ p i) (hpm : ∑ i, p i = 1) (t : E) :
    charFun (finiteWeightedProbability p X hp hpm : Measure E) t =
      ∑ i, (p i : ℂ) * Complex.exp ((inner ℝ (X i) t : ℝ) * Complex.I) := by
  rw [charFun_apply]
  change (∫ x, Complex.exp ((inner ℝ x t : ℝ) * Complex.I)
    ∂(∑ i, ENNReal.ofReal (p i) • Measure.dirac (X i))) = _
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp _), Complex.real_smul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

end FiniteMeasure

variable {α E : Type*} [Fintype α]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Distribution of the rescaled sum of independent copies of a finite row. -/
noncomputable def finiteProductProbability (m : ℕ) (p : α → ℝ) (X : α → E)
    (hp : ∀ i, 0 ≤ p i) (hpm : ∑ i, p i = 1) : ProbabilityMeasure E :=
  finiteWeightedProbability (fun y : Fin m → α => ∏ i, p (y i))
    (fun y => (Real.sqrt (m : ℝ))⁻¹ • ∑ i, X (y i))
    (fun y => Finset.prod_nonneg fun i _ => hp (y i))
    (by
      classical
      rw [← Fintype.prod_sum]
      simp only [hpm, Finset.prod_const_one])

theorem finiteProductProbability_charFun (m : ℕ) (p : α → ℝ) (X : α → E)
    (hp : ∀ i, 0 ≤ p i) (hpm : ∑ i, p i = 1) (t : E) :
    charFun (finiteProductProbability m p X hp hpm : Measure E) t =
      finiteProductCharacteristic m p (fun y => inner ℝ (X y) t) := by
  unfold finiteProductProbability finiteProductCharacteristic
  rw [finiteWeightedProbability_charFun]
  apply Finset.sum_congr rfl
  intro y _
  push_cast
  rw [real_inner_smul_left, sum_inner, div_eq_mul_inv, mul_comm (Real.sqrt (m : ℝ))⁻¹]
  push_cast
  rfl

open scoped Classical in
omit [BorelSpace E] in
theorem finiteProductProbability_apply (m : ℕ) (p : α → ℝ) (X : α → E)
    (hp : ∀ i, 0 ≤ p i) (hpm : ∑ i, p i = 1) {s : Set E} (hs : MeasurableSet s) :
    ((finiteProductProbability m p X hp hpm : ProbabilityMeasure E) : Measure E) s =
      ∑ y : Fin m → α, if (Real.sqrt (m : ℝ))⁻¹ • ∑ i, X (y i) ∈ s
        then ENNReal.ofReal (∏ i, p (y i)) else 0 := by
  classical
  change ((∑ y : Fin m → α, ENNReal.ofReal (∏ i, p (y i)) •
    Measure.dirac ((Real.sqrt (m : ℝ))⁻¹ • ∑ i, X (y i))) : Measure E) s = _
  rw [FunLike.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro y _
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  by_cases h : (Real.sqrt (m : ℝ))⁻¹ • ∑ i, X (y i) ∈ s <;>
    simp [Set.indicator, h]

/-- Lévy convergence for a triangular family of finite symmetric independent row laws. -/
theorem tendsto_finiteProductProbability_of_variance [FiniteDimensional ℝ E]
    {α : ℕ → Type*} [∀ j, Fintype (α j)] {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (p : ∀ j, α j → ℝ) (X : ∀ j, α j → E) (hp : ∀ j i, 0 ≤ p j i)
    (hpm : ∀ j, ∑ i, p j i = 1) (e : ∀ j, Equiv.Perm (α j))
    (hpreserve : ∀ j i, p j (e j i) = p j i) (hflip : ∀ j i, X j (e j i) = -X j i)
    (ν : ProbabilityMeasure E) (v : E → ℝ)
    (hν : ∀ t, charFun (ν : Measure E) t = ((Real.exp (-v t / 2) : ℝ) : ℂ))
    (hV : ∀ t, Tendsto (fun j => ∑ i, p j i * inner ℝ (X j i) t ^ 2) atTop (𝓝 (v t)))
    (hK : ∀ t, ∃ K : ℝ, ∀ j, ∑ i, p j i * inner ℝ (X j i) t ^ 4 ≤ K) :
    Tendsto (fun j => finiteProductProbability (m j) (p j) (X j) (hp j) (hpm j))
      atTop (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  obtain ⟨K, hK⟩ := hK t
  simp only [finiteProductProbability_charFun, hν]
  exact tendsto_finiteProductCharacteristic hm p (fun j i => inner ℝ (X j i) t) hp hpm e hpreserve
    (fun j i => by rw [hflip, inner_neg_left]) (hV t) hK

end Paper
