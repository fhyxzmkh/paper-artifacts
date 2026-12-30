import Paper.BinomialSmoothing
import Mathlib.Analysis.MeanInequalities

set_option autoImplicit false

namespace Paper.ScalarRisk

open scoped BigOperators

/-- Equal marginal moments suffice to bound the expected product. -/
theorem expected_prod_le_common_moment {Ω I : Type*} [Fintype Ω]
    (s : Finset I) (hs : s.Nonempty) (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w)
    (z : Ω → I → ℝ) (hz : ∀ w i, 0 ≤ z w i) (M : ℝ)
    (hM : ∀ i ∈ s, ∑ w, p w * (z w i)^s.card = M) :
    ∑ w, p w * (∏ i ∈ s, z w i) ≤ M := by
  have hcard : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hweights : ∑ i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  have hpow (w : Ω) (i : I) : ((z w i)^s.card)^((s.card : ℝ)⁻¹) = z w i := by
    rw [← Real.rpow_natCast_mul (hz w i), mul_inv_cancel₀ hcard.ne', Real.rpow_one]
  have hprod (w : Ω) : ∏ i ∈ s, z w i ≤ (∑ i ∈ s, (z w i)^s.card) / s.card := by
    have hag := Real.geom_mean_le_arith_mean_weighted s (fun _ => (s.card : ℝ)⁻¹)
      (fun i => (z w i)^s.card) (fun _ _ => inv_nonneg.mpr hcard.le) hweights
      (fun i _ => pow_nonneg (hz w i) _)
    simp_rw [hpow] at hag
    rw [← Finset.mul_sum, mul_comm, ← div_eq_mul_inv] at hag
    exact hag
  calc
    _ ≤ ∑ w, p w * ((∑ i ∈ s, (z w i)^s.card) / s.card) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hprod w) (hp w)
    _ = (∑ i ∈ s, ∑ w, p w * (z w i)^s.card) / s.card := by
      simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_congr rfl hM, Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hcard.ne']

/-- Applies the marginal bound to dependent counts with a common binomial law. -/
theorem expected_inverse_count_prod_le {Ω I : Type*} [Fintype Ω] {m : ℕ} (β : ℝ)
    (s : Finset I) (hs : s.Nonempty) (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w)
    (counts : Ω → I → Fin (m + 1))
    (hbin : ∀ i ∈ s, ∀ k : Fin (m + 1),
      ∑ w, (if counts w i = k then p w else 0) = binomialCountMass m β k.val) :
    ∑ w, p w * (∏ i ∈ s, (1 + ((counts w i).val : ℝ))⁻¹) ≤
      binomialNegativeMoment m β s.card := by
  apply expected_prod_le_common_moment s hs p hp (fun w i => (1 + ((counts w i).val : ℝ))⁻¹)
    (fun _ _ => by positivity)
  intro i hi
  simp only [inv_pow, ← div_eq_mul_inv, binomialNegativeMoment]
  calc
    _ = ∑ w, ∑ k : Fin (m + 1),
        (if counts w i = k then p w else 0) / (1 + (k.val : ℝ))^s.card := by
      apply Finset.sum_congr rfl
      intro w _
      simp only [ite_div, zero_div, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_div, hbin i hi]
      exact Fin.sum_univ_eq_sum_range (fun j => binomialCountMass m β j / (1 + (j : ℝ)) ^ s.card) _

end Paper.ScalarRisk
