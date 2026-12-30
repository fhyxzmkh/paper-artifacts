import Paper.TriangularCosine

open Filter Topology

set_option autoImplicit false

namespace Paper

variable {α : Type*} [Fintype α]

/-- The characteristic factor of a finite symmetric law is its real cosine average. -/
theorem symmetric_exponential_average_eq_cosine (p z : α → ℝ) (e : Equiv.Perm α)
    (hp : ∀ y, p (e y) = p y) (hz : ∀ y, z (e y) = -z y) :
    (∑ y, (p y : ℂ) * Complex.exp ((z y : ℂ) * Complex.I)) =
      ((∑ y, p y * Real.cos (z y)) : ℂ) := by
  have hs : ∑ y, p y * Real.sin (z y) = 0 := by
    have he := Fintype.sum_equiv e
      (fun y => p (e y) * Real.sin (z (e y))) (fun y => p y * Real.sin (z y)) (fun _ => rfl)
    simp only [hp, hz, Real.sin_neg, mul_neg, Finset.sum_neg_distrib] at he
    linarith only [he]
  have he (y : α) : Complex.exp ((z y : ℂ) * Complex.I) =
      (Real.cos (z y) : ℂ) + (Real.sin (z y) : ℂ) * Complex.I := by
    simp only [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  simp only [he, mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, hs, Complex.ofReal_zero, zero_mul, add_zero]

/-- The characteristic function at frequency one for the rescaled independent sum. -/
noncomputable def finiteProductCharacteristic (m : ℕ) (p z : α → ℝ) : ℂ :=
  ∑ x : Fin m → α, (∏ i, (p (x i) : ℂ)) *
    Complex.exp (((∑ i, z (x i)) / Real.sqrt (m : ℝ) : ℝ) * Complex.I)

theorem finiteProductCharacteristic_eq_pow (m : ℕ) (p z : α → ℝ) :
    finiteProductCharacteristic m p z =
      (∑ y, (p y : ℂ) * Complex.exp ((z y / Real.sqrt (m : ℝ) : ℝ) * Complex.I)) ^ m := by
  classical
  unfold finiteProductCharacteristic
  calc
    _ = ∑ x : Fin m → α, ∏ i, (p (x i) : ℂ) *
        Complex.exp ((z (x i) / Real.sqrt (m : ℝ) : ℝ) * Complex.I) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_div, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
        Finset.prod_mul_distrib]
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : Fin m) (y : α) =>
        (p y : ℂ) * Complex.exp ((z y / Real.sqrt (m : ℝ) : ℝ) * Complex.I))]
      simp

theorem finiteProductCharacteristic_eq_scaledCosineAverage (m : ℕ) (p z : α → ℝ)
    (e : Equiv.Perm α) (hp : ∀ y, p (e y) = p y) (hz : ∀ y, z (e y) = -z y) :
    finiteProductCharacteristic m p z = ((scaledCosineAverage m p z ^ m : ℝ) : ℂ) := by
  rw [finiteProductCharacteristic_eq_pow,
    symmetric_exponential_average_eq_cosine p (fun y => z y / Real.sqrt (m : ℝ)) e hp
      (fun y => by rw [hz, neg_div])]
  simp only [scaledCosineAverage, Complex.ofReal_pow, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Characteristic-function convergence for changing finite symmetric row laws. -/
theorem tendsto_finiteProductCharacteristic {α : ℕ → Type*} [∀ j, Fintype (α j)]
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (p z : ∀ j, α j → ℝ) (hp : ∀ j y, 0 ≤ p j y) (hpm : ∀ j, ∑ y, p j y = 1)
    (e : ∀ j, Equiv.Perm (α j)) (hpreserve : ∀ j y, p j (e j y) = p j y)
    (hflip : ∀ j y, z j (e j y) = -z j y)
    {v K : ℝ} (hV : Tendsto (fun j => ∑ y, p j y * z j y ^ 2) atTop (𝓝 v))
    (hK : ∀ j, ∑ y, p j y * z j y ^ 4 ≤ K) :
    Tendsto (fun j => finiteProductCharacteristic (m j) (p j) (z j)) atTop
      (𝓝 ((Real.exp (-v / 2) : ℝ) : ℂ)) := by
  have h := tendsto_scaledCosineAverage_pow hm p z hp hpm hV hK
  refine ((Complex.continuous_ofReal.tendsto _).comp h).congr fun j => ?_
  exact (finiteProductCharacteristic_eq_scaledCosineAverage (m j) (p j) (z j) (e j)
    (hpreserve j) (hflip j)).symm

end Paper
