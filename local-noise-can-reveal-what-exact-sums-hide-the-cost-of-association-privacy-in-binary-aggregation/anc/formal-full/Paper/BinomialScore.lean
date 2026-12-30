import Paper.ScalarRisk.Binomial
import Paper.ScalarRisk.Variance
import Mathlib.Analysis.Calculus.Deriv.Pow

open scoped BigOperators

set_option autoImplicit false

namespace Paper.Score

open ScalarRisk

variable {n : ℕ}

/-- Count law for independent signs with mean μθ. -/
noncomputable def observedMass (n : ℕ) (μ θ : ℝ) (k : Fin (n + 1)) : ℝ :=
  binomialCountMass n ((1 + μ * θ) / 2) k.val

/-- The logarithmic derivative of the binomial likelihood. -/
noncomputable def binomialScore (n : ℕ) (μ θ : ℝ) (k : Fin (n + 1)) : ℝ :=
  let p := (1 + μ * θ) / 2
  μ / (2 * p * (1 - p)) * ((k.val : ℝ) - n * p)

noncomputable def binomialInformation (n : ℕ) (μ θ : ℝ) : ℝ :=
  ∑ k, observedMass n μ θ k * binomialScore n μ θ k ^ 2

theorem observedMass_eq_countMass (μ θ : ℝ) (k : Fin (n + 1)) :
    observedMass n μ θ k = countMass (μ * θ) (fun _ => true) k := by
  let r : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hcount : bitCount (fun _ : Fin n => true) = r := by
    apply Fin.ext
    simp [bitCount, r]
  rw [countMass_of_count_eq (μ * θ) (hcount.trans (bitCount_representative r).symm)]
  change observedMass n μ θ k = scalarMass n (μ * θ) r k
  rw [scalarMass_eq_binomial_convolution]
  simp only [r, Nat.sub_self]
  rw [Finset.sum_eq_single (k.val, 0)]
  · simp [observedMass, binomialCountMass]
  · intro a hA hne
    have ha := Finset.mem_antidiagonal.mp hA
    have ha' : 0 < a.2 := by
      by_contra! h
      apply hne
      have hh : a.2 = 0 := by omega
      exact Prod.ext (by omega) hh
    simp [binomialCountMass, Nat.choose_eq_zero_of_lt ha']
  · simp

@[simp] theorem observedMass_sum (n : ℕ) (μ θ : ℝ) :
    ∑ k, observedMass n μ θ k = 1 := by
  simp [observedMass_eq_countMass]

theorem observedMass_nonneg {μ θ : ℝ} (h : |μ * θ| ≤ 1) (k : Fin (n + 1)) :
    0 ≤ observedMass n μ θ k := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  have h₀ : 0 ≤ (1 + μ * θ) / 2 := by linarith
  have h₁ : 0 ≤ 1 - (1 + μ * θ) / 2 := by linarith
  unfold observedMass binomialCountMass
  positivity

private theorem observedMass_centered_moments (n : ℕ) (μ θ : ℝ) :
    let p := (1 + μ * θ) / 2
    (∑ k, observedMass n μ θ k * ((k.val : ℝ) - n * p)) = 0 ∧
      (∑ k, observedMass n μ θ k * ((k.val : ℝ) - n * p)^2) = n * ((1 - (μ * θ)^2) / 4) := by
  let x : Bits n := fun _ => true
  have hx : ((bitCount x).val : ℝ) = n := by simp [x, bitCount]
  have hm := count_centered_moments (μ * θ) x
  dsimp only at hm
  rw [hx] at hm
  have ha : (n : ℝ) * ((1 - μ * θ) / 2) + μ * θ * n = n * ((1 + μ * θ) / 2) := by ring
  rw [ha] at hm
  simpa only [observedMass_eq_countMass, sum_countMass_mul] using hm

theorem binomialScore_mean_zero (n : ℕ) (μ θ : ℝ) :
    ∑ k, observedMass n μ θ k * binomialScore n μ θ k = 0 := by
  let p := (1 + μ * θ) / 2
  have hm := (observedMass_centered_moments n μ θ).1
  change (∑ k, observedMass n μ θ k * (μ / (2 * p * (1 - p)) *
    ((k.val : ℝ) - n * p))) = 0
  calc
    _ = μ / (2 * p * (1 - p)) * ∑ k, observedMass n μ θ k * ((k.val : ℝ) - n * p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = 0 := by rw [hm, mul_zero]

private theorem mul_pow_pred (k : ℕ) {p : ℝ} (hp : p ≠ 0) :
    (k : ℝ) * p ^ (k - 1) = p ^ k * k / p := by
  cases k
  · simp
  · rw [Nat.succ_sub_one, pow_succ]
    field_simp

theorem observedMass_hasDerivAt {μ θ : ℝ} (h : |μ * θ| < 1) (k : Fin (n + 1)) :
    HasDerivAt (fun z => observedMass n μ z k)
      (observedMass n μ θ k * binomialScore n μ θ k) θ := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp h
  let p := (1 + μ * θ) / 2
  have hp0 : p ≠ 0 := by dsimp [p]; linarith
  have hq0 : 1 - p ≠ 0 := by dsimp [p]; linarith
  have hp : HasDerivAt (fun z => (1 + μ * z) / 2) (μ / 2) θ := by
    simpa only [zero_add, mul_one, Pi.add_apply, id_eq] using
      ((hasDerivAt_const θ (1 : ℝ)).add ((hasDerivAt_id θ).const_mul μ)).div_const 2
  have hq : HasDerivAt (fun z => 1 - (1 + μ * z) / 2) (-(μ / 2)) θ := by
    have hq' := (hasDerivAt_const θ (1 : ℝ)).sub hp
    convert hq' using 1
    simp
  have hprod := ((hp.pow k.val).mul (hq.pow (n - k.val))).const_mul (n.choose k.val : ℝ)
  convert hprod using 1
  · funext z
    simp only [observedMass, binomialCountMass, Pi.mul_apply, Pi.pow_apply]
    ring
  · change (n.choose k.val : ℝ) * p ^ k.val * (1 - p) ^ (n - k.val) *
      (μ / (2 * p * (1 - p)) * ((k.val : ℝ) - n * p)) = _
    change _ = (n.choose k.val : ℝ) *
      ((k.val : ℝ) * p ^ (k.val - 1) * (μ / 2) * (1 - p) ^ (n - k.val) +
        p ^ k.val * ((n - k.val : ℕ) * (1 - p) ^ (n - k.val - 1) * (-(μ / 2))))
    rw [mul_pow_pred k.val hp0, mul_pow_pred (n - k.val) hq0, Nat.cast_sub (Nat.le_of_lt_succ k.isLt)]
    field_simp [hp0, hq0]
    ring

theorem binomialInformation_formula (n : ℕ) {μ θ : ℝ} (h : |μ * θ| < 1) :
    binomialInformation n μ θ = (n : ℝ) * μ ^ 2 / (1 - (μ * θ) ^ 2) := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp h
  let p := (1 + μ * θ) / 2
  have hden : 0 < 1 - (μ * θ) ^ 2 := by nlinarith
  have hp : 2 * p * (1 - p) = (1 - (μ * θ) ^ 2) / 2 := by dsimp [p]; ring
  have hm := (observedMass_centered_moments n μ θ).2
  unfold binomialInformation
  calc
    _ = (μ / (2 * p * (1 - p)))^2 *
          ∑ k, observedMass n μ θ k * ((k.val : ℝ) - n * p)^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by unfold binomialScore; ring)
    _ = _ := by
      rw [hm, hp]
      field_simp [ne_of_gt hden]
      ring

theorem binomialInformation_le (n : ℕ) {μ θ h : ℝ} (hμ : 0 ≤ μ) (hh : |θ| ≤ h)
    (hBound : μ * h < 1) :
    binomialInformation n μ θ ≤ (n : ℝ) * μ ^ 2 / (1 - μ ^ 2 * h ^ 2) := by
  have hNon : 0 ≤ h := (abs_nonneg θ).trans hh
  have habs : |μ * θ| ≤ μ * h := by
    rw [abs_mul, abs_of_nonneg hμ]
    exact mul_le_mul_of_nonneg_left hh hμ
  have hp : 0 < 1 - (μ * h) ^ 2 := by nlinarith [mul_nonneg hμ hNon]
  have hs : (μ * θ) ^ 2 ≤ (μ * h) ^ 2 := (sq_le_sq).mpr
    (by rwa [abs_of_nonneg (mul_nonneg hμ hNon)])
  rw [binomialInformation_formula n (habs.trans_lt hBound), ← mul_pow]
  exact div_le_div_of_nonneg_left (by positivity) hp (by linarith)

end Paper.Score
