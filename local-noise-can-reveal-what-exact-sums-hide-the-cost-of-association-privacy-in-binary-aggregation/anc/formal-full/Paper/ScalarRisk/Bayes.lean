import Paper.ScalarRisk.Count

open scoped BigOperators

set_option autoImplicit false

namespace Paper.ScalarRisk

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The marginal mass of a report under the prior. -/
def predictiveMass (prior : X → ℝ) (mass : X → Y → ℝ) (y : Y) : ℝ :=
  ∑ x, prior x * mass x y

/-- The conditional mean, extended by any chosen rule on reports of zero marginal mass. -/
noncomputable def posteriorMean
    (prior : X → ℝ) (mass : X → Y → ℝ) (target : X → ℝ) (fallback : Y → ℝ) (y : Y) : ℝ :=
  if predictiveMass prior mass y = 0 then fallback y
  else (∑ x, (prior x * mass x y) * target x) / predictiveMass prior mass y

/-- Prior-averaged squared error in a finite experiment. -/
def priorError (prior : X → ℝ) (mass : X → Y → ℝ) (target : X → ℝ) (d : Y → ℝ) : ℝ :=
  ∑ x, prior x * squaredError mass target d x

private theorem priorError_eq_outputSums
    (prior : X → ℝ) (mass : X → Y → ℝ) (target : X → ℝ) (d : Y → ℝ) :
    priorError prior mass target d =
      ∑ y, ∑ x, (prior x * mass x y) * (d y - target x)^2 := by
  unfold priorError squaredError
  simp_rw [Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_comm

omit [Fintype Y] in
private theorem posteriorMean_centered
    {prior : X → ℝ} {mass : X → Y → ℝ} (hp : ∀ x, 0 ≤ prior x)
    (hm : ∀ x y, 0 ≤ mass x y) (target : X → ℝ) (fallback : Y → ℝ) (y : Y) :
    (∑ x, (prior x * mass x y) * (posteriorMean prior mass target fallback y - target x)) = 0 := by
  classical
  let w (x : X) := prior x * mass x y
  let s := ∑ x, w x
  let N := ∑ x, w x * target x
  change (∑ x, w x * (posteriorMean prior mass target fallback y - target x)) = 0
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  change s * posteriorMean prior mass target fallback y - N = 0
  by_cases hs : s = 0
  · have hw (x : X) : w x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun x _ => mul_nonneg (hp x) (hm x y))).mp hs x (Finset.mem_univ x)
    have hN : N = 0 := by simp [N, hw]
    rw [hs, hN, zero_mul, sub_self]
  · have hmean : posteriorMean prior mass target fallback y = N / s := by
      unfold posteriorMean
      exact ite_eq_right hs
    rw [hmean, mul_comm s, div_mul_cancel₀ _ hs, sub_self]

/-- The increase in prior risk is exactly the marginally weighted squared
distance from the posterior mean, including when some reports have zero mass. -/
theorem priorError_eq_posteriorMean_add
    {prior : X → ℝ} {mass : X → Y → ℝ} (hp : ∀ x, 0 ≤ prior x)
    (hm : ∀ x y, 0 ≤ mass x y) (target : X → ℝ) (fallback d : Y → ℝ) :
    priorError prior mass target d =
      priorError prior mass target (posteriorMean prior mass target fallback) +
        ∑ y, predictiveMass prior mass y * (d y - posteriorMean prior mass target fallback y)^2 := by
  rw [priorError_eq_outputSums, priorError_eq_outputSums, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  let w (x : X) := prior x * mass x y
  let m := posteriorMean prior mass target fallback y
  have hcenter : ∑ x, w x * (m - target x) = 0 := posteriorMean_centered hp hm target fallback y
  change (∑ x, w x * (d y - target x)^2) =
    (∑ x, w x * (m - target x)^2) + (∑ x, w x) * (d y - m)^2
  calc
    _ = ∑ x, (w x * (m - target x)^2 +
        (2 * (d y - m)) * (w x * (m - target x)) + w x * (d y - m)^2) := by
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcenter, mul_zero,
        add_zero, ← Finset.sum_mul]

theorem posteriorMean_isBayes
    {prior : X → ℝ} {mass : X → Y → ℝ} (hp : ∀ x, 0 ≤ prior x)
    (hm : ∀ x y, 0 ≤ mass x y) (target : X → ℝ) (fallback d : Y → ℝ) :
    priorError prior mass target (posteriorMean prior mass target fallback) ≤ priorError prior mass target d := by
  rw [priorError_eq_posteriorMean_add hp hm target fallback d]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun y _ => mul_nonneg
      (Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (hm x y)) (sq_nonneg _))

/-- Bayes and worst-case risk of the posterior mean bound the finite minimax risk. -/
theorem minimax_bayesSandwich [Nonempty X]
    {prior : X → ℝ} {mass : X → Y → ℝ} (hp : ∀ x, 0 ≤ prior x)
    (hNorm : ∑ x, prior x = 1) (hm : ∀ x y, 0 ≤ mass x y)
    (target : X → ℝ) (fallback : Y → ℝ) :
    priorError prior mass target (posteriorMean prior mass target fallback) ≤ minimax mass target ∧
      minimax mass target ≤ worstError mass target (posteriorMean prior mass target fallback) := by
  refine ⟨le_ciInf fun d => (posteriorMean_isBayes hp hm target fallback d).trans ?_,
    minimax_le mass target hm _⟩
  unfold priorError
  calc
    (∑ x, prior x * squaredError mass target d x) ≤
        ∑ x, prior x * worstError mass target d :=
      Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (squaredError_le_worstError mass target d x) (hp x)
    _ = _ := by rw [← Finset.sum_mul, hNorm, one_mul]

/-- The posterior-mean certificate for the scalar count experiment in Appendix C. -/
theorem countMinimax_bayesSandwich (n : ℕ) {g : ℝ} (hg : g ∈ Set.Icc 0 1)
    {prior : Fin (n + 1) → ℝ} (hp : ∀ r, 0 ≤ prior r) (hNorm : ∑ r, prior r = 1)
    (fallback : Fin (n + 1) → ℝ) :
    let d := posteriorMean prior (scalarMass n g) (scalarTarget n) fallback
    priorError prior (scalarMass n g) (scalarTarget n) d ≤ Rn n g ∧
      Rn n g ≤ worstError (scalarMass n g) (scalarTarget n) d := by
  exact minimax_bayesSandwich hp hNorm
    (fun r k => countMass_nonneg hg (representative r) k) (scalarTarget n) fallback

end Paper.ScalarRisk
