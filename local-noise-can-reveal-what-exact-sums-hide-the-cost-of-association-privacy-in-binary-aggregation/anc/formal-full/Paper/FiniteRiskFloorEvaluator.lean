import Paper.FiniteRiskBinomialFloor
import Paper.FiniteRiskFloorBounds
import Paper.FiniteRiskFloorConvolution

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 1600000

namespace Paper.ScalarRisk

def floorCountRow (n a b S width : ℕ) (r : Fin (n+1)) : List ℕ :=
  floorPackedRow n width (binomialFloorList r.val a b S) (binomialFloorList (n-r.val) b a S)

noncomputable def floorCountMass (n a b S : ℕ) (r k : Fin (n+1)) : ℕ :=
  floorConvolvedMass (binomialFloorList r.val a b S) (binomialFloorList (n-r.val) b a S) k.val

theorem floorCountMass_scaled_le (n a b S : ℕ) (r k : Fin (n+1)) :
    (a+b)^n * floorCountMass n a b S r k ≤ S^2 * integralCountMass n a b r k :=
  floorConvolvedMass_scaled_le r k _ _
    (fun i => by simpa only [List.getD_eq_getElem?_getD] using binomialFloorList_le r.val a b S i)
    (fun i => by simpa only [List.getD_eq_getElem?_getD] using binomialFloorList_le (n-r.val) b a S i)

theorem floorCountRow_eq {n a b S width : ℕ} (hab : 0 < a+b)
    (hw₀ : 0 < width) (hw : S^2 < 2^width) (r : Fin (n+1)) :
    floorCountRow n a b S width r = List.ofFn (floorCountMass n a b S r) := by
  unfold floorCountRow floorCountMass
  refine floorPackedRow_eq r _ _ (binomialFloorList_length _ _ _ _).le
    (binomialFloorList_length _ _ _ _).le hw₀ ?_
  refine (floorConvolvedMass_total_le hab r _ _ ?_ ?_).trans_lt hw
  · intro i
    simpa only [List.getD_eq_getElem?_getD] using binomialFloorList_le r.val a b S i
  · intro i
    simpa only [List.getD_eq_getElem?_getD] using binomialFloorList_le (n-r.val) b a S i

/-- Upper risk of the fixed grid rule including the exact mass omitted by rounding. -/
def floorCountRiskUpper (n a b S width s : ℕ) (grid : List ℕ) (r : Fin (n+1)) : ℤ :=
  let row := floorCountRow n a b S width r
  endpointRiskRow n s r.val grid row + (↑(S^2-row.sum) : ℤ) * ((n : ℤ)*s)^2

theorem floorCountRiskUpper_eq {n a b S width s : ℕ}
    (hab : 0 < a+b) (hw₀ : 0 < width) (hw : S^2 < 2^width)
    (d : Fin (n+1) → ℕ) (r : Fin (n+1)) :
    floorCountRiskUpper n a b S width s (List.ofFn d) r =
      ((∑ k, floorCountMass n a b S r k * countGridLoss s d r k) +
        (S^2 - ∑ k, floorCountMass n a b S r k) * (n*s)^2 : ℕ) := by
  unfold floorCountRiskUpper
  dsimp only
  rw [floorCountRow_eq hab hw₀ hw, endpointRiskRow_eq_intGridSum, List.sum_ofFn]
  push_cast
  rfl

def floorCountUpperRange (n a b S width s den hi i l : ℕ) (grid : List ℕ) : Bool :=
  (List.ofFn fun j : Fin l =>
    let r : Fin (n+1) := ⟨(i+j.val) % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    decide (floorCountRiskUpper n a b S width s grid r * den ≤
      (hi : ℤ) * ((S : ℤ)^2) * ((n : ℤ)*s)^2)).all id

theorem floorCountUpperRange_sound {n a b S width s den hi i l : ℕ} (grid : List ℕ)
    (h : floorCountUpperRange n a b S width s den hi i l grid = true)
    (r : Fin (n+1)) (hr₁ : i ≤ r.val) (hr₂ : r.val < i+l) :
    floorCountRiskUpper n a b S width s grid r * den ≤ (hi : ℤ) * ((S : ℤ)^2) * ((n : ℤ)*s)^2 := by
  let j : Fin l := ⟨r.val-i, by omega⟩
  have hE : (⟨(i+j.val)%(n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (n+1)) = r := by
    apply Fin.ext
    have he : i+j.val = r.val := by simp [j, Nat.add_sub_of_le hr₁]
    exact (congrArg (fun v => v % (n+1)) he).trans (Nat.mod_eq_of_lt r.isLt)
  unfold floorCountUpperRange at h
  have hz := List.all_eq_true.mp h _ <| List.mem_ofFn.mpr ⟨j,rfl⟩
  simp only [id_eq, hE] at hz
  exact of_decide_eq_true hz

theorem exactGridRisk_upper_of_floorRange {n a b S width s den hi i l : ℕ}
    (hab : 0 < a+b) (hS : 0 < S) (hw₀ : 0 < width) (hw : S^2 < 2^width)
    {grid : List ℕ} {d : Fin (n+1) → ℕ} (hGrid : grid = List.ofFn d)
    (hD : (grid.all fun v => decide (v ≤ s)) = true)
    (h : floorCountUpperRange n a b S width s den hi i l grid = true)
    (r : Fin (n+1)) (hr₁ : i ≤ r.val) (hr₂ : r.val < i+l) :
    endpointRiskRow n s r.val grid (integralMassRow n a b r) * den ≤
      (hi : ℤ) * (((a+b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2) := by
  rw [hGrid, integralMassRow, endpointRiskRow_eq_intGridSum]
  have ht := floorCountUpperRange_sound grid h r hr₁ hr₂
  rw [hGrid, floorCountRiskUpper_eq hab hw₀ hw] at ht
  have hd k : d k ≤ s := by
    rw [hGrid] at hD
    exact of_decide_eq_true (List.all_eq_true.mp hD _ (List.mem_ofFn.mpr ⟨k,rfl⟩))
  have hTest :
      ((∑ k, floorCountMass n a b S r k * countGridLoss s d r k) +
        (S^2 - ∑ k, floorCountMass n a b S r k) * (n*s)^2) * den ≤ hi * S^2 * (n*s)^2 := by
    exact_mod_cast ht
  have hBound := countGridRisk_upper_of_int (integralCountMass n a b r)
    (floorCountMass n a b S r) (countGridLoss s d r)
    (integralCountMass_total n a b r) (floorCountMass_scaled_le n a b S r)
    (countGridLoss_le hd r) (pow_pos hS _) hTest
  rw [mul_assoc] at hBound
  exact_mod_cast hBound

theorem integralWeightedRisk_upper_of_floorRange {n a b S width s den hi i l : ℕ}
    (w : Fin (n+1) → ℕ) (hab : 0 < a+b) (hS : 0 < S) (hw₀ : 0 < width) (hw : S^2 < 2^width)
    {grid : List ℕ} (hGrid : grid = List.ofFn (integralWeightedRule n a b s w))
    (hD : (grid.all fun v => decide (v ≤ s)) = true)
    (h : floorCountUpperRange n a b S width s den hi i l grid = true)
    (r : Fin (n+1)) (hr₁ : i ≤ r.val) (hr₂ : r.val < i+l) :
    integralWeightedRisk n a b s w r * den ≤ (hi : ℤ) * (((a+b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2) := by
  have hBound := exactGridRisk_upper_of_floorRange hab hS hw₀ hw hGrid hD h r hr₁ hr₂
  rw [hGrid] at hBound
  simpa [integralMassRow, endpointRiskRow, List.map_ofFn, zipWith_ofFn, integralWeightedRisk] using hBound

def floorGridBayesNumerator (n a b S width s : ℕ) (w : Fin (n+1) → ℕ) (grid : List ℕ) : ℤ :=
  (List.ofFn fun r : Fin (n+1) => if w r = 0 then 0 else
    (w r : ℤ) * endpointRiskRow n s r.val grid (floorCountRow n a b S width r)).sum

theorem floorGridBayesNumerator_eq {n a b S width s : ℕ}
    (hab : 0 < a+b) (hw₀ : 0 < width) (hw : S^2 < 2^width)
    (w d : Fin (n+1) → ℕ) :
    floorGridBayesNumerator n a b S width s w (List.ofFn d) =
      (∑ r, w r * (∑ k, floorCountMass n a b S r k * countGridLoss s d r k) : ℕ) := by
  rw [floorGridBayesNumerator, List.sum_ofFn]
  simp only [Nat.cast_sum, Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : w r = 0
  · simp [hr]
  · rw [ite_eq_right hr, floorCountRow_eq hab hw₀ hw, endpointRiskRow_eq_intGridSum]
    push_cast
    rfl

theorem weightedBayesLower_of_floor {n a b S width s den lo : ℕ} (w : Fin (n+1) → ℕ)
    (hab : 0 < a+b) (hS : 0 < S) (hw₀ : 0 < width) (hw : S^2 < 2^width)
    {grid : List ℕ} (hGrid : grid = List.ofFn (integralWeightedRule n a b s w))
    (hTest : floorGridBayesNumerator n a b S width s w grid * den ≥
      (lo : ℤ) * (∑ r, w r : ℕ) * (S : ℤ)^2 * ((n : ℤ)*s)^2) :
    (∑ r, (w r : ℤ) * integralWeightedRisk n a b s w r) * den ≥
      (lo : ℤ) * (∑ r, w r : ℕ) * (((a+b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2) := by
  let d := integralWeightedRule n a b s w
  rw [hGrid, floorGridBayesNumerator_eq hab hw₀ hw] at hTest
  have ht : (∑ r, w r * (∑ k, floorCountMass n a b S r k * countGridLoss s d r k)) * den ≥
      lo * (∑ r, w r) * S^2 * (n*s)^2 := by exact_mod_cast hTest
  have h := countGridBayes_lower_of_int w (integralCountMass n a b) (floorCountMass n a b S)
    (countGridLoss s d) (floorCountMass_scaled_le n a b S) (pow_pos hS _) ht
  have hExact r :
      integralWeightedRisk n a b s w r = (∑ k, integralCountMass n a b r k * countGridLoss s d r k : ℕ) := by
    have h := endpointRiskRow_eq_intGridSum (s := s) d (integralCountMass n a b r) r
    simpa [d, endpointRiskRow, List.map_ofFn, zipWith_ofFn, integralWeightedRisk] using h
  simp only [hExact]
  rw [mul_assoc (lo * (∑ r, w r))] at h
  exact_mod_cast h

end Paper.ScalarRisk


