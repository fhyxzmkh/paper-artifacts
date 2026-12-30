import Paper.TriangularLaw

open Filter Topology MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace Paper

variable {α β E : Type*} [Fintype α] [Fintype β]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Normalized independent finite sum with one additional independent finite observation. -/
noncomputable def augmentedFiniteProductProbability
    (m : ℕ) (p : α → ℝ) (X : α → E) (q : β → ℝ) (U : β → E)
    (hp : ∀ i, 0 ≤ p i) (hpm : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i) (hqm : ∑ i, q i = 1) :
    ProbabilityMeasure E :=
  finiteWeightedProbability
    (fun y : (Fin m → α) × β => (∏ i, p (y.1 i)) * q y.2)
    (fun y => (Real.sqrt (m : ℝ))⁻¹ • ((∑ i, X (y.1 i)) + U y.2))
    (fun y => mul_nonneg (Finset.prod_nonneg fun i _ => hp (y.1 i)) (hq y.2))
    (by
      classical
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, hqm, mul_one]
      rw [← Fintype.prod_sum]
      simp only [hpm, Finset.prod_const_one])

open scoped Classical in
omit [BorelSpace E] in
theorem augmentedFiniteProductProbability_apply
    (m : ℕ) (p : α → ℝ) (X : α → E) (q : β → ℝ) (U : β → E)
    (hp : ∀ i, 0 ≤ p i) (hpm : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i) (hqm : ∑ i, q i = 1)
    {s : Set E} (hs : MeasurableSet s) :
    (augmentedFiniteProductProbability m p X q U hp hpm hq hqm : Measure E) s =
      ∑ y : (Fin m → α) × β,
        if (Real.sqrt (m : ℝ))⁻¹ • ((∑ i, X (y.1 i)) + U y.2) ∈ s
        then ENNReal.ofReal ((∏ i, p (y.1 i)) * q y.2) else 0 := by
  unfold augmentedFiniteProductProbability
  exact finiteWeightedProbability_apply _ _ _ _ hs

private theorem augmentedFiniteProductProbability_charFun (m : ℕ) (p : α → ℝ) (X : α → E)
    (q : β → ℝ) (U : β → E)
    (hp : ∀ i, 0 ≤ p i) (hpm : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i) (hqm : ∑ i, q i = 1) (t : E) :
    charFun (augmentedFiniteProductProbability m p X q U hp hpm hq hqm : Measure E) t =
      charFun (finiteProductProbability m p X hp hpm : Measure E) t *
        ∑ j, (q j : ℂ) * Complex.exp ((inner ℝ ((Real.sqrt (m : ℝ))⁻¹ • U j) t : ℝ) * Complex.I) := by
  unfold augmentedFiniteProductProbability finiteProductProbability
  rw [finiteWeightedProbability_charFun, finiteWeightedProbability_charFun, Fintype.sum_prod_type,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  push_cast
  rw [smul_add, inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

theorem tendsto_augmentedFiniteProductProbability [FiniteDimensional ℝ E] {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (p : α → ℝ) (X : α → E) (q : β → ℝ) (U : β → E)
    (hp : ∀ i, 0 ≤ p i) (hpm : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i) (hqm : ∑ i, q i = 1)
    (ν : ProbabilityMeasure E)
    (hν : Tendsto (fun j => finiteProductProbability (m j) p X hp hpm) atTop (𝓝 ν)) :
    Tendsto (fun j => augmentedFiniteProductProbability (m j) p X q U hp hpm hq hqm)
      atTop (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  have hs : Tendsto (fun j => (Real.sqrt (m j : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm))
  let F := fun (z : β) (s : ℝ) =>
    (q z : ℂ) * Complex.exp ((inner ℝ (s • U z) t : ℝ) * Complex.I)
  have hF (z : β) : Continuous (F z) := by unfold F; fun_prop
  have hsum : Tendsto (fun j => ∑ z, F z ((Real.sqrt (m j : ℝ))⁻¹)) atTop (𝓝 1) := by
    have hlim := tendsto_finsetSum Finset.univ (fun z _ => (hF z).continuousAt.tendsto.comp hs)
    have hmass : ∑ z, F z 0 = 1 := by
      simp only [F, zero_smul, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      exact_mod_cast hqm
    rw [hmass] at hlim
    exact hlim
  have hb := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hν) t
  simpa only [augmentedFiniteProductProbability_charFun, F, mul_one] using hb.mul hsum

end Paper
