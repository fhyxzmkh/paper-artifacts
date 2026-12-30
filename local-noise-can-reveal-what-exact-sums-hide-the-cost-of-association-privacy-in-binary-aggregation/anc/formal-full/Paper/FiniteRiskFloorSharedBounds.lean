import Paper.FiniteRiskFloorSharedRows

open scoped BigOperators

set_option autoImplicit false

namespace Paper.ScalarRisk

theorem integralWeightedRisk_upper_of_sharedRange {n a b S width s den hi i l : ℕ}
    (w : Fin (n+1) → ℕ) (hab : 0 < a+b) (hS : 0 < S) (hw₀ : 0 < width) (hw : S^2 < 2^width)
    {grid : List ℕ} (hGrid : grid = List.ofFn (integralWeightedRule n a b s w))
    (hD : (grid.all fun v => decide (v ≤ s)) = true) (hil : i+l ≤ n+1)
    (h : floorCountUpperRangeShared n a b S width s den hi i l grid = true)
    (r : Fin (n+1)) (hr₁ : i ≤ r.val) (hr₂ : r.val < i+l) :
    integralWeightedRisk n a b s w r * den ≤ (hi : ℤ) * (((a+b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2) := by
  rw [floorCountUpperRangeShared_eq n a b S width s den hi i l grid hil] at h
  exact integralWeightedRisk_upper_of_floorRange w hab hS hw₀ hw hGrid hD h r hr₁ hr₂



/-- Share both binomial-factor scans and evaluate squared losses only at positive prior weights. -/
def floorGridBayesSharedNumerator (n a b S width s : ℕ)
    (w : Fin (n+1) → ℕ) (grid : List ℕ) : ℤ :=
  let A := binomialFloorRowsFrom a b (n+1) [S]
  let B := binomialFloorRowsFrom b a (n+1) [S]
  (List.ofFn fun r : Fin (n+1) => if w r = 0 then 0 else
    (w r : ℤ) * endpointRiskRow n s r.val grid
      (floorPackedRow n width (A[r.val]?.getD []) (B[n-r.val]?.getD []))).sum

private theorem binomialFloorRowsFrom_start (n a b S m : ℕ) (hm : m < n+1) :
    (binomialFloorRowsFrom a b (n+1) [S])[m]?.getD [] = binomialFloorList m a b S := by
  change (binomialFloorRowsFrom a b (n+1) (binomialFloorList 0 a b S))[m]?.getD [] = _
  rw [binomialFloorRowsFrom_eq]
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hm)]
  simp only [List.getElem_ofFn, Nat.zero_add, Option.getD_some]

theorem floorGridBayesSharedNumerator_eq (n a b S width s : ℕ)
    (w : Fin (n+1) → ℕ) (grid : List ℕ) :
    floorGridBayesSharedNumerator n a b S width s w grid =
      floorGridBayesNumerator n a b S width s w grid := by
  simp only [floorGridBayesSharedNumerator, floorGridBayesNumerator, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro r _
  have hR := r.isLt
  simp only [binomialFloorRowsFrom_start n a b S r.val hR,
    binomialFloorRowsFrom_start n b a S (n-r.val) (by omega), floorCountRow]

theorem weightedBayesLower_of_shared {n a b S width s den lo : ℕ} (w : Fin (n+1) → ℕ)
    (hab : 0 < a+b) (hS : 0 < S) (hw₀ : 0 < width) (hw : S^2 < 2^width)
    {grid : List ℕ} (hGrid : grid = List.ofFn (integralWeightedRule n a b s w))
    (hTest : floorGridBayesSharedNumerator n a b S width s w grid * den ≥
      (lo : ℤ) * (∑ r, w r : ℕ) * (S : ℤ)^2 * ((n : ℤ)*s)^2) :
    (∑ r, (w r : ℤ) * integralWeightedRisk n a b s w r) * den ≥
      (lo : ℤ) * (∑ r, w r : ℕ) * (((a+b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2) := by
  rw [floorGridBayesSharedNumerator_eq] at hTest
  exact weightedBayesLower_of_floor w hab hS hw₀ hw hGrid hTest


end Paper.ScalarRisk



