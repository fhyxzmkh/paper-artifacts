import Paper.ApproxCurve
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic

open scoped BigOperators

set_option autoImplicit false

namespace Paper

/-- Integer numerator of a binomial layer with positive-part arithmetic. The
common denominator is S times L to the power T. -/
def privacyLayerNumer (T P Q R S i : ℕ) : ℕ :=
  (T.descFactorial i / i.factorial) *
    (S * P ^ i * Q ^ (T - i) - R * Q ^ i * P ^ (T - i))

/-- A certificate may retain a consecutive subset of the nonnegative layers. -/
def privacySubsetNumer (T P Q R S lo hi : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico lo hi, privacyLayerNumer T P Q R S i

private theorem probProductRatio (P Q L T i : ℕ) (hi : i ≤ T) :
    ((P : ℝ) / L)^i * ((Q : ℝ) / L)^(T - i) =
      ((P : ℝ)^i * (Q : ℝ)^(T - i)) / (L : ℝ)^T := by
  rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hi]

private theorem privacyCurve_layerNumer_le {T P Q R S L i : ℕ} {ε u : ℝ}
    (hp : truthProb u = (P : ℝ) / L) (hq : 1 - truthProb u = (Q : ℝ) / L)
    (hL : 0 < L) (hS : 0 < S) (hR : Real.exp ε ≤ (R : ℝ) / S) (hi : i ≤ T) :
    (privacyLayerNumer T P Q R S i : ℝ) / ((S : ℝ) * (L : ℝ)^T) ≤
      (T.choose i : ℝ) * max 0 (truthProb u ^ i * (1 - truthProb u) ^ (T - i) -
        Real.exp ε * ((1 - truthProb u) ^ i * truthProb u ^ (T - i))) := by
  have hs : 0 < (S : ℝ) := by exact_mod_cast hS
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have hD : 0 < (S : ℝ) * (L : ℝ)^T := by positivity
  rw [hq, hp, probProductRatio P Q L T i hi, probProductRatio Q P L T i hi]
  unfold privacyLayerNumer
  rw [← Nat.choose_eq_descFactorial_div_factorial]
  by_cases h : R * Q ^ i * P ^ (T - i) ≤ S * P ^ i * Q ^ (T - i)
  · push_cast [Nat.cast_sub h]
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine le_trans ?_ (le_max_right _ _)
    calc
      _ = ((P : ℝ)^i * (Q : ℝ)^(T - i)) / (L : ℝ)^T -
          ((R : ℝ) / S) * (((Q : ℝ)^i * (P : ℝ)^(T - i)) / (L : ℝ)^T) := by
        field_simp [hs.ne', hl.ne']
      _ ≤ _ := by
        gcongr
  · have hh := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h)
    rw [hh, mul_zero, Nat.cast_zero, zero_div]
    exact mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)

theorem privacyCurve_subsetNumer_le {T P Q R S L lo hi : ℕ} {ε u : ℝ}
    (hp : truthProb u = (P : ℝ) / L) (hq : 1 - truthProb u = (Q : ℝ) / L)
    (hL : 0 < L) (hS : 0 < S) (hR : Real.exp ε ≤ (R : ℝ) / S) (hhi : hi ≤ T + 1) :
    (privacySubsetNumer T P Q R S lo hi : ℝ) / ((S : ℝ) * (L : ℝ)^T) ≤
      privacyCurve T ε u := by
  unfold privacySubsetNumer privacyCurve
  push_cast
  rw [Finset.sum_div]
  let f (i : ℕ) := (T.choose i : ℝ) * max 0 (truthProb u ^ i * (1 - truthProb u) ^ (T - i) -
    Real.exp ε * ((1 - truthProb u) ^ i * truthProb u ^ (T - i)))
  have hs : Finset.Ico lo hi ⊆ Finset.range (T + 1) := by
    intro i hi'
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hi').2.trans_le hhi)
  calc
    _ ≤ ∑ i ∈ Finset.Ico lo hi, f i := by
      apply Finset.sum_le_sum
      intro i hi'
      exact privacyCurve_layerNumer_le hp hq hL hS hR
        (Nat.le_of_lt_succ (Finset.mem_range.mp (hs hi')))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)

theorem privacyCurve_gt_of_subsetNumer_cert {T P Q R S L lo hi : ℕ} {ε u : ℝ}
    (hp : truthProb u = (P : ℝ) / L) (hq : 1 - truthProb u = (Q : ℝ) / L)
    (hL : 0 < L) (hS : 0 < S) (hR : Real.exp ε ≤ (R : ℝ) / S) (hhi : hi ≤ T + 1)
    (hcert : S * L^T < 10^10 * privacySubsetNumer T P Q R S lo hi) :
    (1 / 10^10 : ℝ) < privacyCurve T ε u := by
  have hs : 0 < (S : ℝ) := by exact_mod_cast hS
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have hD : 0 < (S : ℝ) * (L : ℝ)^T := by positivity
  have hcert' : (S : ℝ) * (L : ℝ)^T < (10^10 : ℝ) * (privacySubsetNumer T P Q R S lo hi : ℝ) := by
    exact_mod_cast hcert
  calc
    _ < (privacySubsetNumer T P Q R S lo hi : ℝ) / ((S : ℝ) * (L : ℝ)^T) := by
      apply (div_lt_div_iff₀ (by positivity) hD).mpr
      simpa [mul_comm (privacySubsetNumer T P Q R S lo hi : ℝ)] using hcert'
    _ ≤ _ := privacyCurve_subsetNumer_le hp hq hL hS hR hhi

def approxExpNumerator (ε : ℕ) : ℕ := 2718281829 ^ ε
def approxExpDenominator (ε : ℕ) : ℕ := 1000000000 ^ ε

theorem exp_le_approxCertRatio (ε : ℕ) :
    Real.exp (ε : ℝ) ≤ (approxExpNumerator ε : ℝ) / (approxExpDenominator ε : ℝ) := by
  simp only [approxExpNumerator, approxExpDenominator, Nat.cast_pow, Nat.cast_ofNat, ← div_pow]
  rw [show (ε : ℝ) = (ε : ℝ) * 1 by ring, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_one_lt_d9.le.trans (by norm_num)) _

/-- Gain ceiling recorded as millionths of the dimension-scaled gain. -/
noncomputable def gainCeiling (T cap : ℕ) : ℝ :=
  (cap : ℝ) / (10^6 * (T : ℝ))

theorem approxExpDenominator_pos (ε : ℕ) : 0 < approxExpDenominator ε := by
  unfold approxExpDenominator
  positivity

end Paper
