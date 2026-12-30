import Paper.FiniteRiskPackedBinomial
import Paper.FiniteRiskFloorBounds

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Paper.ScalarRisk

/-- Compute a Bayes-risk lower numerator using packed binomial powers only at supporting inputs. -/
def packedBinomialBayesNumerator (n a b p l s : ℕ) (w : Fin (n+1) → ℕ) (grid : List ℕ) : ℤ :=
  (List.ofFn fun r : Fin (n+1) => if w r = 0 then 0 else
    (w r : ℤ) * endpointRiskRow n s r.val grid (packedBinomialProductRow n a b p l r)).sum

theorem packedBinomialBayesNumerator_eq {n a b p l s : ℕ}
    (hn : 0 < n) (hab : 0 < a+b) (hl : 0 < l)
    (hMass : (2^p)^2 < 2^(p+l)-1) (hMask : (n+1)*(2^l-1) < 2^(p+l)-1)
    (w d : Fin (n+1) → ℕ) :
    packedBinomialBayesNumerator n a b p l s w (List.ofFn d) =
      (∑ r, w r * (∑ k, packedBinomialProductMass n a b p l r k * countGridLoss s d r k) : ℕ) := by
  rw [packedBinomialBayesNumerator, List.sum_ofFn]
  simp only [Nat.cast_sum, Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : w r = 0
  · simp [hr]
  · rw [ite_eq_right hr, packedBinomialProductRow_eq hn hab hl hMass hMask, endpointRiskRow_eq_intGridSum]
    push_cast
    rfl

theorem weightedBayesLower_of_packedBinomial {n a b p l s den lo : ℕ} (w : Fin (n+1) → ℕ)
    (hn : 0 < n) (hab : 0 < a+b) (hl : 0 < l)
    (hMass : (2^p)^2 < 2^(p+l)-1) (hMask : (n+1)*(2^l-1) < 2^(p+l)-1)
    {grid : List ℕ} (hGrid : grid = List.ofFn (integralWeightedRule n a b s w))
    (hTest : packedBinomialBayesNumerator n a b p l s w grid * den ≥
      (lo : ℤ) * (∑ r, w r : ℕ) * ((2 : ℤ)^p)^2 * ((n : ℤ)*s)^2) :
    (∑ r, (w r : ℤ) * integralWeightedRisk n a b s w r) * den ≥
      (lo : ℤ) * (∑ r, w r : ℕ) * (((a+b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2) := by
  let d := integralWeightedRule n a b s w
  rw [hGrid, packedBinomialBayesNumerator_eq hn hab hl hMass hMask] at hTest
  have ht : (∑ r, w r * (∑ k, packedBinomialProductMass n a b p l r k * countGridLoss s d r k)) * den ≥
      lo * (∑ r, w r) * ((2 : ℕ)^p)^2 * (n*s)^2 := by exact_mod_cast hTest
  have h := countGridBayes_lower_of_int w (integralCountMass n a b) (packedBinomialProductMass n a b p l)
    (countGridLoss s d) (packedBinomialProductMass_scaled_le hn hab hl hMass hMask)
    (pow_pos (pow_pos (by decide : (0 : ℕ) < 2) _) _) ht
  have hExact r :
      integralWeightedRisk n a b s w r = (∑ k, integralCountMass n a b r k * countGridLoss s d r k : ℕ) := by
    have h := endpointRiskRow_eq_intGridSum (s := s) d (integralCountMass n a b r) r
    simpa [d, endpointRiskRow, List.map_ofFn, zipWith_ofFn, integralWeightedRisk] using h
  simp only [hExact]
  rw [mul_assoc (lo * (∑ r, w r))] at h
  exact_mod_cast h

end Paper.ScalarRisk

