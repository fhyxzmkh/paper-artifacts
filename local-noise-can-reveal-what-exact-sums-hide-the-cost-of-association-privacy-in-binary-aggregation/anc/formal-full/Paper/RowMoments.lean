import Paper.GainEnergy

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

theorem weight_le_exp_mul_uniformAverage (Q : Channel T) (ε : ℝ) (h : PureLDP Q ε)
    (x y : Row T) : Q.weight x y ≤ Real.exp ε * uniformAverage Q y := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x' _ => h x x' y
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hc : 0 < (Fintype.card (Row T) : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < _)
  unfold uniformAverage
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hc).2 (by simpa only [mul_comm (Q.weight x y)] using hsum)

theorem uniformAverage_nonneg (Q : Channel T) (y : Row T) : 0 ≤ uniformAverage Q y :=
  div_nonneg (Finset.sum_nonneg fun x _ => Q.nonneg x y) (Nat.cast_nonneg _)

theorem uniformAverage_sum (Q : Channel T) : ∑ y, uniformAverage Q y = 1 := by
  simp only [uniformAverage, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp [Q.mass]

theorem rowMoment_le_exp_mul_average (Q : Channel T) (ε : ℝ) (h : PureLDP Q ε)
    (x : Row T) (g : Row T → ℝ) (hg : ∀ y, 0 ≤ g y) :
    ∑ y, Q.weight x y * g y ≤ Real.exp ε * (∑ y, uniformAverage Q y * g y) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_le_exp_mul_uniformAverage Q ε h x y) (hg y)

theorem zero_average_projection_on_support (Q : Channel T) (ε : ℝ) (h : PureLDP Q ε)
    (g : Row T → ℝ) (r : ℕ)
    (hz : ∑ y, uniformAverage Q y * |g y| ^ r = 0)
    (x y : Row T) (hxy : 0 < Q.weight x y) : g y = 0 := by
  have hn (z : Row T) : 0 ≤ uniformAverage Q z * |g z| ^ r :=
    mul_nonneg (uniformAverage_nonneg Q z) (pow_nonneg (abs_nonneg _) _)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hn z)).1 hz y (Finset.mem_univ y)
  have hP : 0 < uniformAverage Q y :=
    (mul_pos_iff_of_pos_left (Real.exp_pos ε)).1
      (hxy.trans_le (weight_le_exp_mul_uniformAverage Q ε h x y))
  by_contra hne
  exact (pow_ne_zero r (fun hz => hne (abs_eq_zero.mp hz))) ((mul_eq_zero.mp hterm).resolve_left hP.ne')

noncomputable def conditionalDensity (Q : Channel T) (x y : Row T) : ℝ :=
  (Fintype.card (Row T) : ℝ) * Q.weight x y

theorem conditionalDensity_nonneg (Q : Channel T) (x y : Row T) :
    0 ≤ conditionalDensity Q x y := mul_nonneg (Nat.cast_nonneg _) (Q.nonneg x y)

theorem uniformMean_conditionalDensity (Q : Channel T) (y : Row T) :
    uniformMean (fun x => conditionalDensity Q x y) = uniformOutputDensity Q y := by
  simp only [uniformMean, conditionalDensity, ← Finset.mul_sum, mul_div_assoc,
    uniformOutputDensity, uniformAverage]

theorem conditionalDensity_le (Q : Channel T) (ε : ℝ) (h : PureLDP Q ε) (x y : Row T) :
    conditionalDensity Q x y ≤ Real.exp ε * uniformOutputDensity Q y := by
  unfold conditionalDensity uniformOutputDensity
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (weight_le_exp_mul_uniformAverage Q ε h x y) (Nat.cast_nonneg _)

noncomputable def tiltedDensityDirection (Q : Channel T) (t : Fin T) (y : Row T) : ℝ :=
  uniformMean (fun x => conditionalDensity Q x y * sign (x t))

theorem tiltedDensityDirection_energy_at (Q : Channel T) (ε : ℝ)
    (h : PureLDP Q ε) (y : Row T) :
    ∑ t, (tiltedDensityDirection Q t y) ^ 2 ≤ Real.exp ε * (uniformOutputDensity Q y) ^ 2 := by
  classical
  let f (x : Row T) := conditionalDensity Q x y
  let p := uniformOutputDensity Q y
  have hcoef (t : Fin T) : tiltedDensityDirection Q t y = walshCoeff f {t} := by
    simp only [tiltedDensityDirection, uniformMean, walshCoeff, rawWalsh, walshChar_singleton, f]
  have h₁ : (∑ t, (tiltedDensityDirection Q t y) ^ 2) ≤
      uniformMean (fun x => (f x) ^ 2) := by
    let s : Finset (Finset (Fin T)) := Finset.univ.image fun t : Fin T => ({t} : Finset (Fin T))
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun I => (walshCoeff f I) ^ 2)
      (Finset.subset_univ s) (fun _ _ _ => sq_nonneg _)
    unfold s at hsum
    rw [Finset.sum_image Finset.singleton_injective.injOn, walsh_parseval] at hsum
    simpa only [hcoef] using hsum
  have h₂ : (∑ x, f x ^ 2) ≤ ∑ x, (Real.exp ε * p) * f x := by
    apply Finset.sum_le_sum
    intro x _
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (conditionalDensity_le Q ε h x y) (conditionalDensity_nonneg Q x y)
  refine h₁.trans ?_
  have hdiv := div_le_div_of_nonneg_right h₂ (Nat.cast_nonneg (Fintype.card (Row T)))
  rw [← Finset.mul_sum, mul_div_assoc] at hdiv
  change uniformMean (fun x => f x ^ 2) ≤ (Real.exp ε * p) * uniformMean f at hdiv
  rw [show uniformMean f = p from uniformMean_conditionalDensity Q y] at hdiv
  rw [pow_two, ← mul_assoc]
  exact hdiv

theorem tiltedDensityDirection_total_energy (Q : Channel T) (ε : ℝ) (h : PureLDP Q ε) :
    ∑ t, uniformMean (fun y => (tiltedDensityDirection Q t y) ^ 2) ≤
      Real.exp ε * uniformMean (fun y => (uniformOutputDensity Q y) ^ 2) := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun y _ => tiltedDensityDirection_energy_at Q ε h y)
  simp only [← Finset.mul_sum] at hsum
  simp only [uniformMean, ← Finset.sum_div, ← mul_div_assoc]
  rw [Finset.sum_comm]
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)

end Paper