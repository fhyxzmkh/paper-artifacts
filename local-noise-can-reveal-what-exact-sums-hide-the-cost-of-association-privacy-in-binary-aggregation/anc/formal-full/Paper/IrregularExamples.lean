import Paper.Cube

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

private noncomputable def rowPointMass (z : Row T) (y : Row T) : ℝ :=
  open scoped Classical in if y = z then 1 else 0

private theorem rowPointMass_nonneg (z y : Row T) : 0 ≤ rowPointMass z y := by
  classical
  unfold rowPointMass
  split <;> norm_num

private theorem rowPointMass_expect (z : Row T) (f : Row T → ℝ) :
    ∑ y, rowPointMass z y * f y = f z := by
  classical
  simp [rowPointMass, ite_mul]

/-- Reports the same fair sign in every coordinate, independently of the input. -/
noncomputable def commonSignMass (y : Row T) : ℝ :=
  (rowPointMass (fun _ => true) y + rowPointMass (fun _ => false) y) / 2

theorem commonSignMass_nonneg (y : Row T) : 0 ≤ commonSignMass y :=
  div_nonneg (add_nonneg (rowPointMass_nonneg _ _) (rowPointMass_nonneg _ _)) (by norm_num)

theorem commonSignMass_expect (f : Row T → ℝ) :
    ∑ y, commonSignMass y * f y = (f (fun _ => true) + f (fun _ => false)) / 2 := by
  calc
    _ = ((∑ y, rowPointMass (fun _ => true) y * f y) +
        ∑ y, rowPointMass (fun _ => false) y * f y) / 2 := by
      unfold commonSignMass
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by rw [rowPointMass_expect, rowPointMass_expect]

theorem commonSignMass_sum (T : ℕ) : ∑ y : Row T, commonSignMass y = 1 := by
  simpa using (commonSignMass_expect (fun _ : Row T => (1 : ℝ)))

theorem commonSignMass_mean (t : Fin T) : ∑ y : Row T, commonSignMass y * sign (y t) = 0 := by
  rw [commonSignMass_expect]
  norm_num [sign]

noncomputable def commonSignMix (Q : Channel T) (mixWeight : ℝ) (hWeight : mixWeight ∈ Set.Icc (0 : ℝ) 1) :
    Channel T where
  weight x y := (1 - mixWeight) * Q.weight x y + mixWeight * commonSignMass y
  nonneg x y := add_nonneg (mul_nonneg (sub_nonneg.2 hWeight.2) (Q.nonneg x y))
    (mul_nonneg hWeight.1 (commonSignMass_nonneg y))
  mass x := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Q.mass, commonSignMass_sum, mul_one]
    ring

theorem commonSignMix_pureLDP (Q : Channel T) {mixWeight ε : ℝ} (hWeight : mixWeight ∈ Set.Icc (0 : ℝ) 1)
    (hε : 0 ≤ ε) (hQ : PureLDP Q ε) : PureLDP (commonSignMix Q mixWeight hWeight) ε := by
  intro x x' y
  change (1 - mixWeight) * Q.weight x y + mixWeight * commonSignMass y ≤
    Real.exp ε * ((1 - mixWeight) * Q.weight x' y + mixWeight * commonSignMass y)
  have hconstant : mixWeight * commonSignMass y ≤ Real.exp ε * (mixWeight * commonSignMass y) := by
    calc
      _ = 1 * (mixWeight * commonSignMass y) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.2 hε)
        (mul_nonneg hWeight.1 (commonSignMass_nonneg y))
  calc
    _ ≤ (1 - mixWeight) * (Real.exp ε * Q.weight x' y) + Real.exp ε * (mixWeight * commonSignMass y) :=
      add_le_add (mul_le_mul_of_nonneg_left (hQ x x' y) (sub_nonneg.2 hWeight.2))
        hconstant
    _ = _ := by ring

theorem commonSignMix_calibrated (Q : Channel T) (μ : Fin T → ℝ) {mixWeight : ℝ}
    (hWeight : mixWeight ∈ Set.Icc (0 : ℝ) 1) (hlt : mixWeight < 1) (hQ : Calibrated Q μ) :
    Calibrated (commonSignMix Q mixWeight hWeight) (fun t => (1 - mixWeight) * μ t) := by
  intro t
  refine ⟨mul_pos (sub_pos.2 hlt) (hQ t).1, fun x => ?_⟩
  change ∑ y, ((1 - mixWeight) * Q.weight x y + mixWeight * commonSignMass y) * sign (y t) =
    (1 - mixWeight) * μ t * sign (x t)
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    commonSignMass_mean, mul_zero, add_zero, (hQ t).2 x]

/-- A single atom yields an exponential lower bound on the mixture's density norm. -/
theorem commonSignMix_densityL2_lower (Q : Channel T) {mixWeight : ℝ} (hWeight : mixWeight ∈ Set.Icc (0 : ℝ) 1) :
    mixWeight * Real.sqrt ((2 : ℝ) ^ T) / 2 ≤ densityL2 (commonSignMix Q mixWeight hWeight) := by
  classical
  let y : Row T := fun _ => true
  let N : ℝ := Fintype.card (Row T)
  let P := commonSignMix Q mixWeight hWeight
  have hN : 0 < N := by
    dsimp [N]
    rw [cube_card, Nat.cast_pow, Nat.cast_ofNat]
    positivity
  have hfair : 1 / 2 ≤ commonSignMass y := by
    have hy : rowPointMass (fun _ => true) y = 1 := by simp [rowPointMass, y]
    rw [commonSignMass, hy]
    linarith [rowPointMass_nonneg (fun _ => false) y]
  have hpoint : mixWeight * N / 2 ≤ uniformOutputDensity P y := by
    have hrow (x : Row T) : mixWeight / 2 ≤ P.weight x y := by
      have hh := mul_le_mul_of_nonneg_left hfair hWeight.1
      have hq := mul_nonneg (sub_nonneg.2 hWeight.2) (Q.nonneg x y)
      change mixWeight / 2 ≤ (1 - mixWeight) * Q.weight x y + mixWeight * commonSignMass y
      linarith only [hh, hq]
    calc
      _ = ∑ _ : Row T, mixWeight / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
        ring
      _ ≤ ∑ x, P.weight x y := Finset.sum_le_sum fun x _ => hrow x
      _ = _ := by
        unfold uniformOutputDensity uniformAverage
        change (∑ x, P.weight x y) = N * ((∑ x, P.weight x y) / N)
        field_simp
  have hsum : uniformOutputDensity P y ^ 2 ≤ ∑ z, uniformOutputDensity P z ^ 2 :=
    Finset.single_le_sum (f := fun z => uniformOutputDensity P z ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
  have hN_eq : N = (2 : ℝ) ^ T := by simp only [N, cube_card, Nat.cast_pow, Nat.cast_ofNat]
  rw [← hN_eq]
  unfold densityL2
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ hN).2
  calc
    _ = (mixWeight * N / 2) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hN.le]
      ring
    _ ≤ uniformOutputDensity P y ^ 2 := pow_le_pow_left₀
      (div_nonneg (mul_nonneg hWeight.1 hN.le) (by norm_num)) hpoint 2
    _ ≤ _ := hsum

end Paper
