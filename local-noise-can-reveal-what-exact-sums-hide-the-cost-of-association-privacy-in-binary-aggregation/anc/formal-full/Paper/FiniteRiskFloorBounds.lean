import Paper.FiniteRiskPackedPrior

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

namespace Paper.ScalarRisk

/-- Integer grid loss before dividing by the squared target-grid denominator. -/
def countGridLoss {n : ℕ} (s : ℕ) (d : Fin (n+1) → ℕ) (r k : Fin (n+1)) : ℕ :=
  (((n : ℤ) * d k - (s : ℤ) * r.val)^2).toNat

theorem cast_countGridLoss {n : ℕ} (s : ℕ) (d : Fin (n+1) → ℕ) (r k : Fin (n+1)) :
    (countGridLoss s d r k : ℤ) = ((n : ℤ) * d k - (s : ℤ) * r.val)^2 :=
  Int.toNat_of_nonneg (sq_nonneg _)

theorem countGridLoss_le {n s : ℕ} {d : Fin (n+1) → ℕ} (hd : ∀ k, d k ≤ s)
    (r k : Fin (n+1)) :
    countGridLoss s d r k ≤ (n*s)^2 := by
  have hD : (d k : ℤ) ≤ (s : ℤ) := by exact_mod_cast hd k
  have hI : (r.val : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.le_of_lt_succ r.isLt
  have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg _
  have hs : (0 : ℤ) ≤ s := Int.natCast_nonneg _
  have h₀ : (n : ℤ) * d k ≤ n * s := mul_le_mul_of_nonneg_left hD hn
  have h₁ : (s : ℤ) * r.val ≤ s * n := mul_le_mul_of_nonneg_left hI hs
  have ha : 0 ≤ (n : ℤ) * d k := by positivity
  have hb : 0 ≤ (s : ℤ) * r.val := by positivity
  have hbnd : -((n : ℤ) * s) ≤ (n : ℤ) * d k - (s : ℤ) * r.val ∧
      (n : ℤ) * d k - (s : ℤ) * r.val ≤ (n : ℤ) * s := by
    rw [mul_comm (s : ℤ) n] at h₁
    exact ⟨by linarith only [ha,h₁], by linarith only [hb,h₀]⟩
  have hsq := sq_le_sq' hbnd.1 hbnd.2
  rw [← cast_countGridLoss] at hsq
  exact_mod_cast hsq

theorem endpointRiskRow_eq_intGridSum {n s : ℕ} (d p : Fin (n+1) → ℕ) (r : Fin (n+1)) :
    endpointRiskRow n s r.val (List.ofFn d) (List.ofFn p) = (∑ k, p k * countGridLoss s d r k : ℕ) := by
  rw [endpointRiskRow, List.map_ofFn, zipWith_ofFn, List.sum_ofFn]
  simp only [Nat.cast_sum, Nat.cast_mul, cast_countGridLoss, Function.comp_apply]

/-- A pointwise lower mass model yields a lower risk bound and an upper risk certificate
using the mass omitted by the model. -/
theorem countGridRisk_scaled_bounds {Y : Type} [Fintype Y] {D S M : ℕ}
    (p q loss : Y → ℕ) (hp : ∑ k, p k = D) (hqp : ∀ k, D*q k ≤ S*p k)
    (hLoss : ∀ k, loss k ≤ M) :
    D * (∑ k, q k * loss k) ≤ S * (∑ k, p k * loss k) ∧
      S * (∑ k, p k * loss k) ≤
        D * ((∑ k, q k * loss k) + (S - ∑ k, q k) * M) := by
  let δ k := S*p k - D*q k
  have hpoint k : D*q k + δ k = S*p k := Nat.add_sub_of_le (hqp k)
  have hδ : D*(∑ k, q k) + (∑ k, δ k) = D*S := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [hpoint, ← Finset.mul_sum, hp, Nat.mul_comm]
  have hδ' : (∑ k, δ k) = D*(S - ∑ k, q k) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hExact :
      D*(∑ k, q k * loss k) + (∑ k, δ k * loss k) = S*(∑ k, p k * loss k) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Nat.mul_assoc, ← Nat.add_mul, hpoint]
  have hMax : (∑ k, δ k * loss k) ≤ D*(S - ∑ k, q k)*M := by
    rw [← hδ', Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (hLoss k)
  refine ⟨by omega, ?_⟩
  rw [Nat.mul_add, ← Nat.mul_assoc, ← hExact]
  exact Nat.add_le_add_left hMax _

theorem countGridRisk_upper_of_int {Y : Type} [Fintype Y] {D S M den hi : ℕ}
    (p q loss : Y → ℕ) (hp : ∑ k, p k = D) (hqp : ∀ k, D*q k ≤ S*p k)
    (hLoss : ∀ k, loss k ≤ M) (hS : 0 < S)
    (hTest : ((∑ k, q k * loss k) + (S - ∑ k, q k)*M) * den ≤ hi*S*M) :
    (∑ k, p k * loss k) * den ≤ hi*D*M := by
  refine Nat.le_of_mul_le_mul_left ?_ hS
  calc
    S * ((∑ k, p k * loss k) * den) =
        (S * (∑ k, p k * loss k)) * den := by ring
    _ ≤ (D * ((∑ k, q k * loss k) + (S - ∑ k, q k)*M)) * den :=
      Nat.mul_le_mul_right _ (countGridRisk_scaled_bounds p q loss hp hqp hLoss).2
    _ = D * (((∑ k, q k * loss k) + (S - ∑ k, q k)*M) * den) := by ring
    _ ≤ D * (hi*S*M) := Nat.mul_le_mul_left _ hTest
    _ = S * (hi*D*M) := by ring

theorem countGridBayes_lower_of_int {Y K : Type} [Fintype Y] [Fintype K] {D S M den lo : ℕ}
    (w : K → ℕ) (p q loss : K → Y → ℕ)
    (hqp : ∀ r k, D*q r k ≤ S*p r k) (hS : 0 < S)
    (hTest : (∑ r, w r * (∑ k, q r k * loss r k)) * den ≥ lo * (∑ r, w r) * S * M) :
    (∑ r, w r * (∑ k, p r k * loss r k)) * den ≥ lo * (∑ r, w r) * D * M := by
  refine Nat.le_of_mul_le_mul_left ?_ hS
  have hrow r : D * (∑ k, q r k * loss r k) ≤ S * (∑ k, p r k * loss r k) := by
    simp only [Finset.mul_sum, ← Nat.mul_assoc]
    exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ (hqp r k)
  have hsum :
      D * (∑ r, w r * (∑ k, q r k * loss r k)) ≤
        S * (∑ r, w r * (∑ k, p r k * loss r k)) := by
    calc
      _ = ∑ r, D * (w r * (∑ k, q r k * loss r k)) := by rw [Finset.mul_sum]
      _ ≤ ∑ r, S * (w r * (∑ k, p r k * loss r k)) := by
        apply Finset.sum_le_sum
        intro r _
        rw [Nat.mul_left_comm D, Nat.mul_left_comm S]
        exact Nat.mul_le_mul_left _ (hrow r)
      _ = _ := by rw [Finset.mul_sum]
  calc
    S * (lo * (∑ r, w r) * D * M) = D * (lo * (∑ r, w r) * S * M) := by ring
    _ ≤ D * ((∑ r, w r * (∑ k, q r k * loss r k)) * den) := Nat.mul_le_mul_left _ hTest
    _ = (D * (∑ r, w r * (∑ k, q r k * loss r k))) * den := by ring
    _ ≤ (S * (∑ r, w r * (∑ k, p r k * loss r k))) * den := Nat.mul_le_mul_right _ hsum
    _ = S * ((∑ r, w r * (∑ k, p r k * loss r k)) * den) := by ring

end Paper.ScalarRisk





