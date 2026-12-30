import Paper.ScalarRisk.Bayes
import Paper.ScalarRisk.Binomial

open scoped BigOperators

set_option autoImplicit false

namespace Paper.ScalarRisk

private def chooseForCertificate (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n - k).factorial) else 0

private theorem chooseForCertificate_eq (n k : ℕ) :
    chooseForCertificate n k = n.choose k := by
  unfold chooseForCertificate
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹k ≤ n›).symm
  · exact (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge ‹¬ k ≤ n›)).symm

private def ratBinomialMass (m : ℕ) (p : ℚ) (k : ℕ) : ℚ :=
  (chooseForCertificate m k : ℚ) * p ^ k * (1 - p) ^ (m - k)

private theorem cast_ratBinomialMass (m : ℕ) (p : ℚ) (k : ℕ) :
    (ratBinomialMass m p k : ℝ) = binomialCountMass m (p : ℝ) k := by
  simp [ratBinomialMass, binomialCountMass, chooseForCertificate_eq]

/-- The finite count experiment evaluated with exact rational arithmetic. -/
def ratScalarMass (n : ℕ) (g : ℚ) (r k : Fin (n + 1)) : ℚ :=
  ∑ ij ∈ Finset.antidiagonal k.val,
    ratBinomialMass r.val ((1 + g) / 2) ij.1 *
      ratBinomialMass (n - r.val) ((1 - g) / 2) ij.2

theorem cast_ratScalarMass {n : ℕ} (g : ℚ) (r k : Fin (n + 1)) :
    (ratScalarMass n g r k : ℝ) = scalarMass n (g : ℝ) r k := by
  rw [scalarMass_eq_binomial_convolution]
  simp [ratScalarMass, Rat.cast_sum, cast_ratBinomialMass]

private def ratScalarTarget (n : ℕ) (r : Fin (n + 1)) : ℚ := (r.val : ℚ) / n

private theorem cast_ratScalarTarget {n : ℕ} (r : Fin (n + 1)) :
    (ratScalarTarget n r : ℝ) = scalarTarget n r := by simp [ratScalarTarget, scalarTarget]

private def ratPriorMass (n : ℕ) (p : Fin (n + 1) → ℚ) (g : ℚ)
    (k : Fin (n + 1)) : ℚ :=
  ∑ r, if p r = 0 then 0 else p r * ratScalarMass n g r k

private theorem cast_ratPriorMass {n : ℕ} (p : Fin (n + 1) → ℚ) (g : ℚ) (k : Fin (n + 1)) :
    (ratPriorMass n p g k : ℝ) = predictiveMass (fun r => (p r : ℝ)) (scalarMass n (g : ℝ)) k := by
  unfold ratPriorMass predictiveMass
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : p r = 0 <;> simp [hr, cast_ratScalarMass]

/-- Rational posterior mean of the count, with a half guess on zero mass reports. -/
def ratScalarPosterior (n : ℕ) (p : Fin (n + 1) → ℚ) (g : ℚ) (k : Fin (n + 1)) : ℚ :=
  if ratPriorMass n p g k = 0 then 1 / 2 else
    (∑ r, if p r = 0 then 0 else (p r * ratScalarMass n g r k) * ratScalarTarget n r) /
      ratPriorMass n p g k

theorem cast_ratScalarPosterior {n : ℕ} (p : Fin (n + 1) → ℚ) (g : ℚ) (k : Fin (n + 1)) :
    (ratScalarPosterior n p g k : ℝ) =
      posteriorMean (fun r => (p r : ℝ)) (scalarMass n (g : ℝ)) (scalarTarget n) (fun _ => 1 / 2) k := by
  unfold ratScalarPosterior posteriorMean
  rw [← cast_ratPriorMass]
  by_cases hk : ratPriorMass n p g k = 0
  · simp [hk]
  simp only [ite_eq_right hk, Rat.cast_div, Rat.cast_sum, Rat.cast_eq_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : p r = 0 <;> simp [hr, cast_ratScalarMass, cast_ratScalarTarget]

def ratScalarPosteriorRisk (n : ℕ) (p : Fin (n + 1) → ℚ) (g : ℚ) (r : Fin (n + 1)) : ℚ :=
  ∑ k, ratScalarMass n g r k * (ratScalarPosterior n p g k - ratScalarTarget n r)^2

theorem cast_ratScalarPosteriorRisk {n : ℕ} (p : Fin (n + 1) → ℚ) (g : ℚ) (r : Fin (n + 1)) :
    (ratScalarPosteriorRisk n p g r : ℝ) =
      squaredError (scalarMass n (g : ℝ)) (scalarTarget n)
        (posteriorMean (fun t => (p t : ℝ)) (scalarMass n (g : ℝ)) (scalarTarget n) (fun _ => 1 / 2)) r := by
  simp [ratScalarPosteriorRisk, squaredError, Rat.cast_sum, cast_ratScalarMass, cast_ratScalarPosterior,
    cast_ratScalarTarget]

def ratScalarPosteriorBayesRisk (n : ℕ) (p : Fin (n + 1) → ℚ) (g : ℚ) : ℚ :=
  ∑ r, if p r = 0 then 0 else p r * ratScalarPosteriorRisk n p g r

theorem cast_ratScalarPosteriorBayesRisk {n : ℕ} (p : Fin (n + 1) → ℚ) (g : ℚ) :
    (ratScalarPosteriorBayesRisk n p g : ℝ) =
      priorError (fun t => (p t : ℝ)) (scalarMass n (g : ℝ)) (scalarTarget n)
        (posteriorMean (fun t => (p t : ℝ)) (scalarMass n (g : ℝ)) (scalarTarget n) (fun _ => 1 / 2)) := by
  unfold ratScalarPosteriorBayesRisk priorError
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : p r = 0 <;> simp [hr, cast_ratScalarPosteriorRisk]

/-- Equally likely endpoint counts in a nonempty bit sample. -/
def ratEndpointPrior (n : ℕ) (r : Fin (n + 1)) : ℚ :=
  if r = 0 ∨ r = Fin.last n then 1 / 2 else 0

theorem ratEndpointPrior_nonneg (n : ℕ) (r : Fin (n + 1)) : 0 ≤ ratEndpointPrior n r := by
  unfold ratEndpointPrior
  split <;> norm_num

theorem ratEndpointPrior_sum {n : ℕ} (hn : n ≠ 0) : ∑ r, ratEndpointPrior n r = 1 := by
  have he (r : Fin (n + 1)) : ratEndpointPrior n r =
      (if r = 0 then (1/2 : ℚ) else 0) + (if r = Fin.last n then (1/2 : ℚ) else 0) := by
    have hneq : (0 : Fin (n + 1)) ≠ Fin.last n := by
      intro h
      exact hn (congrArg Fin.val h).symm
    by_cases h₀ : r = 0 <;> by_cases h₁ : r = Fin.last n
    · exact (hneq (h₀.symm.trans h₁)).elim
    · simp [ratEndpointPrior, h₀, hn]
    · simp [ratEndpointPrior, h₁, hn]
    · simp [ratEndpointPrior, h₀, h₁]
  simp_rw [he]
  norm_num [Finset.sum_add_distrib]

end Paper.ScalarRisk

