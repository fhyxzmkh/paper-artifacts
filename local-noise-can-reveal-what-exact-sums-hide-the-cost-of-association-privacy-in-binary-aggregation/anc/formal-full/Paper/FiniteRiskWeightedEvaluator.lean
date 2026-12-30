import Paper.FiniteRiskRowEvaluator
import Paper.FiniteRiskWeightedPrior

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16384

namespace Paper.ScalarRisk

private theorem zipOfFn {α β γ : Type} {n : ℕ} (f : α → β → γ)
    (a : Fin n → α) (b : Fin n → β) :
    List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn (fun i => f (a i) (b i)) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

private theorem integralMassRows_expand {n a b : ℕ} (ha : 0 < a) :
    integralMassRows n a b = List.ofFn (fun r : Fin (n+1) => List.ofFn (integralCountMass n a b r)) :=
  integralMassRows_eq ha

private def columnTotals (n : ℕ) : List (List ℕ) → List ℕ :=
  fun rows => rows.foldr (List.zipWith Nat.add) (List.ofFn fun _ : Fin n => 0)

private theorem columnTotals_eq_ofFn {m n : ℕ} (v : Fin m → Fin n → ℕ) :
    columnTotals n (List.ofFn (fun r => List.ofFn (v r))) =
      List.ofFn (fun k => ∑ r, v r k) := by
  induction m with
  | zero => simp [columnTotals]
  | succ m ih =>
    rw [show (List.ofFn (fun r : Fin (m+1) => List.ofFn (v r))) =
      List.ofFn (v 0) :: List.ofFn (fun r : Fin m => List.ofFn (v r.succ)) from List.ofFn_succ]
    change List.zipWith Nat.add (List.ofFn (v 0))
      (columnTotals n (List.ofFn (fun r : Fin m => List.ofFn (v r.succ)))) = _
    rw [ih, zipOfFn]
    congr 1
    funext k
    exact (Fin.sum_univ_succ (fun r => v r k)).symm

private def scaleRow (w : ℕ) (row : List ℕ) : List ℕ :=
  if w = 0 then row.map (fun _ => 0) else row.map (w * ·)

private theorem scaleRow_eq_ofFn {n : ℕ} (f : Fin n → ℕ) (w : ℕ) :
    scaleRow w (List.ofFn f) = List.ofFn (fun k => w*f k) := by
  unfold scaleRow
  split
  · rename_i hw
    subst w
    rw [List.map_ofFn]
    simp only [zero_mul]
    rfl
  · rw [List.map_ofFn]
    rfl

private def weightColumns (n : ℕ) (rows : List (List ℕ)) (w : Fin (n+1) → ℕ) : List ℕ :=
  columnTotals (n+1) (List.zipWith scaleRow (List.ofFn w) rows)

private theorem weightColumns_eq_ofFn {n a b : ℕ} (ha : 0 < a) (w : Fin (n+1) → ℕ) :
    weightColumns n (integralMassRows n a b) w =
      List.ofFn (fun k => ∑ r, w r * integralCountMass n a b r k) := by
  rw [weightColumns, integralMassRows_expand ha, zipOfFn]
  simp_rw [scaleRow_eq_ofFn, columnTotals_eq_ofFn]

def fastWeightedPredictive (n a b : ℕ) (w : Fin (n+1) → ℕ) : List ℕ :=
  weightColumns n (integralMassRows n a b) w

theorem fastWeightedPredictive_eq {n a b : ℕ} (ha : 0 < a) (w : Fin (n+1) → ℕ) :
    fastWeightedPredictive n a b w = List.ofFn (integralPriorPredictive n a b w) :=
  weightColumns_eq_ofFn ha w

private def weightedGrid (n s : ℕ) (rows : List (List ℕ)) (w : Fin (n+1) → ℕ) : List ℕ :=
  List.zipWith (fun u z => s*u / (n*z)) (weightColumns n rows (fun r => w r * r.val))
    (weightColumns n rows w)

private theorem weightedGrid_eq {n a b s : ℕ} (ha : 0 < a) (w : Fin (n+1) → ℕ) :
    weightedGrid n s (integralMassRows n a b) w = List.ofFn (integralWeightedRule n a b s w) := by
  rw [weightedGrid, weightColumns_eq_ofFn ha, weightColumns_eq_ofFn ha, zipOfFn]
  rfl

private def weightedRiskRow (n s r : ℕ) (grid row : List ℕ) : ℤ :=
  (List.zipWith (fun (f : ℕ) (z : ℤ) => (f : ℤ)*z^2) row
    (grid.map fun (y : ℕ) => (n : ℤ)*y - (s : ℤ)*r)).sum

/-- Compute the entire risk vector by walking adjacent exact count laws and using the
weighted integer-grid posterior. -/
def fastWeightedRiskList (n a b s : ℕ) (w : Fin (n+1) → ℕ) : List ℤ :=
  let rows := integralMassRows n a b
  let grid := weightedGrid n s rows w
  List.zipWith (fun row r => weightedRiskRow n s r grid row)
    rows (List.ofFn fun i : Fin (n+1) => i.val)

theorem fastWeightedRiskList_eq {n a b s : ℕ} (ha : 0 < a) (w : Fin (n+1) → ℕ) :
    fastWeightedRiskList n a b s w = List.ofFn (integralWeightedRisk n a b s w) := by
  unfold fastWeightedRiskList
  dsimp only
  rw [weightedGrid_eq ha, integralMassRows_expand ha]
  simp only [zipOfFn, weightedRiskRow, List.map_ofFn]
  congr 1

def fastWeightedBayesNumerator (n a b s : ℕ) (w : Fin (n+1) → ℕ) : ℤ :=
  (List.zipWith (fun (x : ℕ) (y : ℤ) => (x : ℤ)*y)
    (List.ofFn w) (fastWeightedRiskList n a b s w)).sum

theorem fastWeightedBayesNumerator_eq {n a b s : ℕ} (ha : 0 < a) (w : Fin (n+1) → ℕ) :
    fastWeightedBayesNumerator n a b s w = ∑ r, (w r : ℤ)*integralWeightedRisk n a b s w r := by
  rw [fastWeightedBayesNumerator, fastWeightedRiskList_eq ha, zipOfFn, List.sum_ofFn]

theorem weightedPredictive_positive_of_fastCheck {n a b : ℕ} (ha : 0 < a) (w : Fin (n+1) → ℕ)
    (h : (fastWeightedPredictive n a b w).all (fun v => decide (0 < v)) = true) (k : Fin (n+1)) :
    0 < integralPriorPredictive n a b w k := by
  rw [fastWeightedPredictive_eq ha] at h
  exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_ofFn.mpr ⟨k,rfl⟩))

theorem weightedRiskUpper_of_fastCheck {n a b s den hi : ℕ} (ha : 0 < a) (w : Fin (n+1) → ℕ)
    (h : (fastWeightedRiskList n a b s w).all (fun v => decide
      (v * den ≤ (hi : ℤ) * (((a + b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2))) = true)
    (r : Fin (n+1)) :
    integralWeightedRisk n a b s w r * den ≤ (hi : ℤ) * (((a + b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2) := by
  rw [fastWeightedRiskList_eq ha] at h
  exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_ofFn.mpr ⟨r,rfl⟩))

end Paper.ScalarRisk



