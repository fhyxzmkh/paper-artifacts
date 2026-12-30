import Paper.FiniteRiskPackedRows
import Paper.FiniteRiskWeightedPrior

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

namespace Paper.ScalarRisk

/-- Packed prior predictive or signal coefficients, evaluating only the prior's support. -/
def packedPriorMass (n a b width : ℕ) (w : Fin (n+1) → ℕ) : ℕ :=
  (List.ofFn fun r : Fin (n+1) => if w r = 0 then 0
    else w r * packedCountRow n a b width r.val).sum

theorem packedPriorMass_eq (n a b width : ℕ) (w : Fin (n+1) → ℕ) :
    packedPriorMass n a b width w =
      ∑ k : Fin (n+1), integralPriorPredictive n a b w k * ((2 : ℕ)^width)^k.val := by
  rw [packedPriorMass, List.sum_ofFn]
  calc
    _ = ∑ r : Fin (n+1), ∑ k : Fin (n+1),
        (w r * integralCountMass n a b r k) * ((2 : ℕ)^width)^k.val := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : w r = 0
      · simp [hr]
      · simp only [hr, ite_false, packedCountRow, countNumerator_eval_eq_sum, Finset.mul_sum, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [integralPriorPredictive, Finset.sum_mul]

theorem integralPriorPredictive_total (n a b : ℕ) (w : Fin (n+1) → ℕ) :
    (∑ k, integralPriorPredictive n a b w k) = (∑ r, w r) * (a+b)^n := by
  unfold integralPriorPredictive
  rw [Finset.sum_comm, Finset.sum_mul]
  simp only [← Finset.mul_sum, integralCountMass_total]

def packedPredDigit (width v k : ℕ) : ℕ :=
  (v >>> (width*k)) &&& ((2 : ℕ)^width-1)

theorem packedPredDigit_eq (n a b width : ℕ) (w : Fin (n+1) → ℕ)
    (hWidth : (∑ r, w r) * (a+b)^n < (2 : ℕ)^width) (hWidth₀ : 0 < width) (k : Fin (n+1)) :
    packedPredDigit width (packedPriorMass n a b width w) k.val = integralPriorPredictive n a b w k := by
  rw [packedPredDigit, packedDigit_eq, packedPriorMass_eq]
  exact packedFiniteDigit_eq width _ ((integralPriorPredictive_total n a b w).trans_lt hWidth) hWidth₀ k

def packedPriorPredictiveList (n a b width : ℕ) (w : Fin (n+1) → ℕ) : List ℕ :=
  let z := packedPriorMass n a b width w
  List.ofFn fun k : Fin (n+1) => packedPredDigit width z k.val

theorem packedPriorPredictiveList_eq {n a b width : ℕ} (w : Fin (n+1) → ℕ)
    (hWidth : (∑ r, w r) * (a+b)^n < (2 : ℕ)^width) (hWidth₀ : 0 < width) :
    packedPriorPredictiveList n a b width w = List.ofFn (integralPriorPredictive n a b w) := by
  exact congrArg List.ofFn (funext fun k => packedPredDigit_eq n a b width w hWidth hWidth₀ k)

def packedWeightedGrid (n a b width s : ℕ) (w : Fin (n+1) → ℕ) : List ℕ :=
  let z := packedPriorMass n a b width w
  let u := packedPriorMass n a b width (fun r => w r * r.val)
  List.ofFn fun k : Fin (n+1) =>
    s * packedPredDigit width u k.val / (n * packedPredDigit width z k.val)

theorem packedWeightedGrid_eq {n a b width s : ℕ} (w : Fin (n+1) → ℕ)
    (hWidth : (n+1)*(∑ r, w r)*(a+b)^n < (2 : ℕ)^width) (hWidth₀ : 0 < width) :
    packedWeightedGrid n a b width s w = List.ofFn (integralWeightedRule n a b s w) := by
  let S := ∑ r, w r
  have h₁ : (∑ r, w r) * (a+b)^n < (2 : ℕ)^width := by
    apply LT.lt.trans_le' hWidth
    exact Nat.mul_le_mul_right _ (by
      calc
        S = 1*S := (Nat.one_mul _).symm
        _ ≤ (n+1)*S := Nat.mul_le_mul_right _ (by omega))
  have h₂ : (∑ r, w r * r.val) * (a+b)^n < (2 : ℕ)^width := by
    apply LT.lt.trans_le' hWidth
    apply Nat.mul_le_mul_right
    rw [Nat.mul_comm (n+1), Finset.sum_mul]
    exact Finset.sum_le_sum fun r _ => Nat.mul_le_mul_left _ r.isLt.le
  simp only [packedWeightedGrid]
  apply congrArg List.ofFn
  funext k
  rw [packedPredDigit_eq n a b width _ h₁ hWidth₀,
    packedPredDigit_eq n a b width _ h₂ hWidth₀]
  rfl

theorem packedPriorPredictive_positive_of_check {n a b width : ℕ} (w : Fin (n+1) → ℕ)
    (hW : (∑ r, w r) * (a+b)^n < (2 : ℕ)^width) (hW₀ : 0 < width)
    (h : (packedPriorPredictiveList n a b width w).all (fun z => decide (0 < z)) = true)
    (k : Fin (n+1)) : 0 < integralPriorPredictive n a b w k := by
  rw [packedPriorPredictiveList_eq w hW hW₀] at h
  exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_ofFn.mpr ⟨k,rfl⟩))

private theorem weightedRiskRow_eq {n a b s : ℕ} (w : Fin (n+1) → ℕ) (r : Fin (n+1)) :
    endpointRiskRow n s r.val (List.ofFn (integralWeightedRule n a b s w)) (integralMassRow n a b r) =
      integralWeightedRisk n a b s w r := by
  simp [integralMassRow, endpointRiskRow, List.map_ofFn, zipWith_ofFn, integralWeightedRisk]

/-- Evaluate the Bayes numerator on just the supporting rows. -/
def packedWeightedBayesNumerator (n a b width s : ℕ) (w : Fin (n+1) → ℕ) : ℤ :=
  let grid := packedWeightedGrid n a b width s w
  (List.ofFn fun r : Fin (n+1) => if w r = 0 then 0
    else (w r : ℤ) * endpointRiskRow n s r.val grid (unpackCountRow n a b width r)).sum

theorem packedWeightedBayesNumerator_eq {n a b width s : ℕ} (w : Fin (n+1) → ℕ)
    (hWidth : (n+1)*(∑ r, w r)*(a+b)^n < (2 : ℕ)^width)
    (hW : (a+b)^n < (2 : ℕ)^width) (hW₀ : 0 < width) :
    packedWeightedBayesNumerator n a b width s w = ∑ r, (w r : ℤ)*integralWeightedRisk n a b s w r := by
  simp only [packedWeightedBayesNumerator, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : w r = 0
  · simp [hr]
  · rw [ite_eq_right hr, packedWeightedGrid_eq w hWidth hW₀, unpackCountRow_eq _ _ _ _ hW hW₀,
      weightedRiskRow_eq]

def packedWeightedUpperChunk (n a b width s den hi i l : ℕ) (w : Fin (n+1) → ℕ) : Bool :=
  let grid := packedWeightedGrid n a b width s w
  let bound := (((a+b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2)
  checkCountRows a b (rowUpperCheck n s den hi bound grid) l i
    (unpackCountRow n a b width ⟨i % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

theorem integralWeightedRisk_upper_of_packedChunk {n a b width s den hi i l : ℕ}
    (w : Fin (n+1) → ℕ) (ha : 0 < a) (hW : (a+b)^n < (2 : ℕ)^width) (hW₀ : 0 < width)
    (hWidth : (n+1)*(∑ r, w r)*(a+b)^n < (2 : ℕ)^width)
    (hi₀ : i ≤ n) (hil : i+l ≤ n+1)
    (h : packedWeightedUpperChunk n a b width s den hi i l w = true)
    (r : Fin (n+1)) (hr₁ : i ≤ r.val) (hr₂ : r.val < i+l) :
    integralWeightedRisk n a b s w r * den ≤ (hi : ℤ) * (((a + b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2) := by
  unfold packedWeightedUpperChunk at h
  have hi : (⟨i % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (n+1)) = ⟨i, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [packedWeightedGrid_eq w hWidth hW₀, unpackCountRow_eq _ _ _ _ hW hW₀, hi] at h
  have hc := checkCountRows_sound (n := n) ha _ i l hi₀ hil h r hr₁ hr₂
  unfold rowUpperCheck at hc
  rw [weightedRiskRow_eq] at hc
  exact of_decide_eq_true hc

theorem integerPrior_reflect {n : ℕ} {w : Fin (n+1) → ℕ} (hw : ∀ r, w r.rev = w r)
    (r : Fin (n+1)) : integerPrior w r.rev = integerPrior w r := by
  simp only [integerPrior, hw]



/-- Check with an independently verified posterior grid so chunks share the same data. -/
def packedWeightedUpperChunkGrid (n a b width s den hi i l : ℕ) (grid : List ℕ) : Bool :=
  let bound := (((a+b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2)
  checkCountRows a b (rowUpperCheck n s den hi bound grid) l i
    (unpackCountRow n a b width ⟨i % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

theorem integralWeightedRisk_upper_of_packedChunkGrid {n a b width s den hi i l : ℕ}
    (w : Fin (n+1) → ℕ) (ha : 0 < a) (hW : (a+b)^n < (2 : ℕ)^width) (hW₀ : 0 < width)
    {grid : List ℕ} (hGrid : grid = List.ofFn (integralWeightedRule n a b s w))
    (hi₀ : i ≤ n) (hil : i+l ≤ n+1)
    (h : packedWeightedUpperChunkGrid n a b width s den hi i l grid = true)
    (r : Fin (n+1)) (hr₁ : i ≤ r.val) (hr₂ : r.val < i+l) :
    integralWeightedRisk n a b s w r * den ≤ (hi : ℤ) * (((a + b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2) := by
  unfold packedWeightedUpperChunkGrid at h
  have hi : (⟨i % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (n+1)) = ⟨i, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [hGrid, unpackCountRow_eq _ _ _ _ hW hW₀, hi] at h
  have hc := checkCountRows_sound (n := n) ha _ i l hi₀ hil h r hr₁ hr₂
  unfold rowUpperCheck at hc
  rw [weightedRiskRow_eq] at hc
  exact of_decide_eq_true hc

def packedWeightedBayesNumeratorGrid (n a b width s : ℕ) (w : Fin (n+1) → ℕ)
    (grid : List ℕ) : ℤ :=
  (List.ofFn fun r : Fin (n+1) => if w r = 0 then 0
    else (w r : ℤ) * endpointRiskRow n s r.val grid (unpackCountRow n a b width r)).sum

theorem packedWeightedBayesNumeratorGrid_eq {n a b width s : ℕ} (w : Fin (n+1) → ℕ)
    (hW : (a+b)^n < (2 : ℕ)^width) (hW₀ : 0 < width)
    {grid : List ℕ} (hGrid : grid = List.ofFn (integralWeightedRule n a b s w)) :
    packedWeightedBayesNumeratorGrid n a b width s w grid =
      ∑ r, (w r : ℤ)*integralWeightedRisk n a b s w r := by
  simp only [packedWeightedBayesNumeratorGrid, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : w r = 0
  · simp [hr]
  · rw [ite_eq_right hr, hGrid, unpackCountRow_eq _ _ _ _ hW hW₀, weightedRiskRow_eq]


end Paper.ScalarRisk



