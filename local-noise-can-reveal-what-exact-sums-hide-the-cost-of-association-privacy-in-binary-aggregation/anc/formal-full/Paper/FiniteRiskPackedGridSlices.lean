import Paper.FiniteRiskPackedPrior

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Paper.ScalarRisk

/-- Positivity of every predictive coordinate when the prior gives mass to raw count zero. -/
theorem integralPriorPredictive_positive_of_zero {n a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (w : Fin (n+1) → ℕ) (hw : 0 < w 0) (k : Fin (n+1)) :
    0 < integralPriorPredictive n a b w k := by
  have hCount : 0 < integralCountMass n a b 0 k := by
    rw [integralCountMass_startRow, binomialNumerator]
    exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (Nat.le_of_lt_succ k.isLt)) (pow_pos hb _)) (pow_pos ha _)
  unfold integralPriorPredictive
  exact (Nat.mul_pos hw hCount).trans_le
    (Finset.single_le_sum (f := fun r => w r * integralCountMass n a b r k)
      (by simp) (Finset.mem_univ (0 : Fin (n+1))))

/-- Check a contiguous slice of the exact grid. The large predictive and signal
integers are introduced once per slice. -/
def packedWeightedGridSlice (n a b width s i len : ℕ)
    (w : Fin (n+1) → ℕ) (grid : List ℕ) : Bool :=
  let z := packedPriorMass n a b width w
  let u := packedPriorMass n a b width (fun r => w r*r.val)
  (List.ofFn fun j : Fin len =>
    let k := i+j.val
    decide (grid[k]?.getD 0 = s*packedPredDigit width u k / (n*packedPredDigit width z k))).all id

theorem packedWeightedGridSlice_sound {n a b width s i len : ℕ}
    (w : Fin (n+1) → ℕ) (grid : List ℕ)
    (hWidth : (n+1)*(∑ r, w r)*(a+b)^n < (2 : ℕ)^width) (hW₀ : 0 < width)
    (h : packedWeightedGridSlice n a b width s i len w grid = true)
    (k : Fin (n+1)) (hi : i ≤ k.val) (hk : k.val < i+len) :
    grid[k.val]?.getD 0 = integralWeightedRule n a b s w k := by
  let j : Fin len := ⟨k.val-i, by omega⟩
  have hj : i+j.val = k.val := Nat.add_sub_of_le hi
  unfold packedWeightedGridSlice at h
  have hTest := List.all_eq_true.mp h _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  simp only [id_eq, hj] at hTest
  have hPoint := of_decide_eq_true hTest
  let d := packedWeightedGrid n a b width s w
  have hD : d.length = n+1 := by simp [d, packedWeightedGrid]
  have hRaw :
      d[k.val]?.getD 0 =
        s*packedPredDigit width (packedPriorMass n a b width (fun r => w r*r.val)) k.val /
        (n*packedPredDigit width (packedPriorMass n a b width w) k.val) := by
    rw [List.getElem?_eq_getElem (hD.symm ▸ k.isLt)]
    simp only [d, packedWeightedGrid, Option.getD_some, List.getElem_ofFn]
  rw [show d = List.ofFn (integralWeightedRule n a b s w) from packedWeightedGrid_eq w hWidth hW₀,
    List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using k.isLt),
    Option.getD_some, List.getElem_ofFn] at hRaw
  exact hPoint.trans hRaw.symm

/-- Coordinate certificates assemble into equality of the full posterior grid. -/
theorem weightedGrid_eq_of_coordinates {n a b s : ℕ} (w : Fin (n+1) → ℕ) (grid : List ℕ)
    (hLen : grid.length = n+1)
    (h : ∀ k : Fin (n+1), grid[k.val]?.getD 0 = integralWeightedRule n a b s w k) :
    grid = List.ofFn (integralWeightedRule n a b s w) := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using hLen
  · intro i hi _
    have hf := h ⟨i,hLen ▸ hi⟩
    rw [List.getElem?_eq_getElem hi, Option.getD_some] at hf
    simpa only [List.getElem_ofFn] using hf

end Paper.ScalarRisk

