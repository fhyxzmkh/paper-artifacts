import Paper.FiniteRiskRowRecurrence
import Paper.FiniteRiskRounded

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 900000

namespace Paper.ScalarRisk

private def chooseViaFactorial (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

private theorem chooseViaFactorial_eq (n k : ℕ) : chooseViaFactorial n k = n.choose k := by
  unfold chooseViaFactorial
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹k ≤ n›).symm
  · exact (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge ‹¬ k ≤ n›)).symm

def binomialList (n a b : ℕ) : List ℕ :=
  List.ofFn fun i : Fin (n+1) => chooseViaFactorial n i.val * a^i.val * b^(n-i.val)

theorem binomialList_eq (n a b : ℕ) :
    binomialList n a b = List.ofFn fun i : Fin (n+1) => binomialNumerator n a b i.val := by
  simp [binomialList, binomialNumerator, chooseViaFactorial_eq]

def integralMassRow (n a b : ℕ) (r : Fin (n+1)) : List ℕ :=
  List.ofFn (integralCountMass n a b r)

theorem generate_next_row {n a b : ℕ} (ha : 0 < a) (r : Fin n) :
    nextIntegralMassRow a b 0 0 (integralMassRow n a b r.castSucc) =
      integralMassRow n a b r.succ := by
  let idx k : Fin (n+1) := ⟨k % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hi (k : Fin (n+1)) : idx k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  let old := fun k => integralCountMass n a b r.castSucc (idx k)
  let new := fun k => integralCountMass n a b r.succ (idx k)
  have hOld (k : Fin (n+1)) : old (0+k.val) = integralCountMass n a b r.castSucc k := by
    simp only [old, Nat.zero_add, hi]
  have hNew (k : Fin (n+1)) : new (0+k.val) = integralCountMass n a b r.succ k := by
    simp only [new, Nat.zero_add, hi]
  unfold integralMassRow
  rw [show List.ofFn (integralCountMass n a b r.castSucc) = List.ofFn (fun k : Fin (n+1) => old (0+k.val)) by
    congr 1
    funext k
    exact (hOld k).symm]
  rw [show List.ofFn (integralCountMass n a b r.succ) = List.ofFn (fun k : Fin (n+1) => new (0+k.val)) by
    congr 1
    funext k
    exact (hNew k).symm]
  refine nextIntegralMassRow_ofFn a b ha old new (n+1) 0 0 0 ?_ ?_
  · have hz : idx 0 = 0 := Fin.ext (Nat.zero_mod _)
    simpa only [old, new, hz, mul_zero, add_zero] using integralCountMass_consecutive_start n a b r
  · intro k _ hk
    let j : Fin n := ⟨k, by omega⟩
    have h₁ : idx (k+1) = j.succ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have h₂ : idx k = j.castSucc := Fin.ext (Nat.mod_eq_of_lt (by omega))
    simpa only [old, new, h₁, h₂] using integralCountMass_consecutive n a b r j

private def successiveRows (a b : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | m+1, r => r :: successiveRows a b m (nextIntegralMassRow a b 0 0 r)

private theorem successiveRows_eq {n a b : ℕ} (ha : 0 < a) (l i : ℕ) (h : i+l ≤ n+1)
    (hi : i < n+1) :
    successiveRows a b l (integralMassRow n a b ⟨i, hi⟩) =
      List.ofFn (fun j : Fin l => integralMassRow n a b ⟨i+j.val, by omega⟩) := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih =>
    rw [successiveRows, List.ofFn_succ]
    have hz : (⟨i + (0 : Fin (l+1)).val, by omega⟩ : Fin (n+1)) = ⟨i, hi⟩ := by
      apply Fin.ext
      simp
    rw [hz]
    congr 1
    cases l with
    | zero => rfl
    | succ l =>
      have hi' : i < n := by omega
      have he := generate_next_row (b := b) ha (⟨i,hi'⟩ : Fin n)
      change nextIntegralMassRow a b 0 0 (integralMassRow n a b ⟨i,hi⟩) =
        integralMassRow n a b ⟨i+1, by omega⟩ at he
      rw [he, ih (i+1) (by omega) (by omega)]
      congr 1
      funext j
      congr 1
      apply Fin.ext
      simp only [Fin.val_succ]
      omega

/-- All unnormalized rows computed by the exact adjacent-input-count recurrence. -/
def integralMassRows (n a b : ℕ) : List (List ℕ) :=
  successiveRows a b (n+1) (binomialList n b a)

theorem integralMassRows_eq {n a b : ℕ} (ha : 0 < a) :
    integralMassRows n a b = List.ofFn (fun r : Fin (n+1) => integralMassRow n a b r) := by
  have he : binomialList n b a = integralMassRow n a b 0 := by
    simp [binomialList_eq, integralMassRow, integralCountMass_startRow]
  rw [integralMassRows, he]
  have hz : (⟨0, by omega⟩ : Fin (n+1)) = 0 := Fin.ext rfl
  have heq := successiveRows_eq (n := n) (b := b) ha (n+1) 0 (by omega) (by omega)
  rw [hz] at heq
  rw [heq]
  congr 1
  funext r
  congr 1
  exact Fin.ext (Nat.zero_add _)

theorem zipWith_ofFn {α β γ : Type} {n : ℕ} (f : α → β → γ)
    (a : Fin n → α) (b : Fin n → β) :
    List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn (fun i => f (a i) (b i)) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

def roundedEndpointList (n a b s : ℕ) : List ℕ :=
  List.zipWith (fun x y => s*y / (x+y)) (binomialList n b a) (binomialList n a b)

theorem roundedEndpointList_eq (n a b s : ℕ) :
    roundedEndpointList n a b s = List.ofFn (integralEndpointRule n a b s) := by
  simp only [roundedEndpointList, binomialList_eq, zipWith_ofFn]
  congr 1
  funext i
  rw [integralEndpointRule, integralEndpointSum, integralCountMass_lastRow, integralCountMass_startRow]

def endpointRiskRow (n s r : ℕ) (grid row : List ℕ) : ℤ :=
  (List.zipWith (fun (w : ℕ) (z : ℤ) => (w : ℤ) * z^2) row
    (grid.map fun (y : ℕ) => (n : ℤ) * y - (s : ℤ) * r)).sum

/-- A single pass computes the integer risk vector of the grid posterior. -/
def fastEndpointRiskList (n a b s : ℕ) : List ℤ :=
  let grid := roundedEndpointList n a b s
  List.zipWith (fun row r => endpointRiskRow n s r grid row)
    (integralMassRows n a b) (List.ofFn fun i : Fin (n+1) => i.val)

theorem fastEndpointRiskList_eq {n a b s : ℕ} (ha : 0 < a) :
    fastEndpointRiskList n a b s = List.ofFn (integralEndpointRisk n a b s) := by
  rw [fastEndpointRiskList, integralMassRows_eq ha, roundedEndpointList_eq]
  simp only [zipWith_ofFn, integralMassRow, endpointRiskRow, List.map_ofFn]
  congr 1

theorem endpointRiskUpper_of_fastCheck {n a b s den hi : ℕ} (ha : 0 < a)
    (h : (fastEndpointRiskList n a b s).all (fun v => decide
      (v * den ≤ (hi : ℤ) * (((a + b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2))) = true)
    (r : Fin (n+1)) :
    integralEndpointRisk n a b s r * den ≤ (hi : ℤ) * (((a + b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2) := by
  rw [fastEndpointRiskList_eq ha] at h
  exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_ofFn.mpr ⟨r, rfl⟩))


theorem integralEndpointSum_positive {n a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (k : Fin (n+1)) : 0 < integralEndpointSum n a b k := by
  rw [integralEndpointSum, integralCountMass_startRow, integralCountMass_lastRow]
  have hc : 0 < n.choose k.val := Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
  have h : 0 < binomialNumerator n b a k.val :=
    Nat.mul_pos (Nat.mul_pos hc (pow_pos hb _)) (pow_pos ha _)
  omega

def fastEndpointRiskStart (n a b s : ℕ) : ℤ :=
  endpointRiskRow n s 0 (roundedEndpointList n a b s) (binomialList n b a)

def fastEndpointRiskLast (n a b s : ℕ) : ℤ :=
  endpointRiskRow n s n (roundedEndpointList n a b s) (binomialList n a b)

theorem fastEndpointRiskStart_eq (n a b s : ℕ) :
    fastEndpointRiskStart n a b s = integralEndpointRisk n a b s 0 := by
  have he : binomialList n b a = integralMassRow n a b 0 := by
    simp [binomialList_eq, integralMassRow, integralCountMass_startRow]
  rw [fastEndpointRiskStart, roundedEndpointList_eq, he]
  simp [integralMassRow, endpointRiskRow, List.map_ofFn, zipWith_ofFn, integralEndpointRisk]

theorem fastEndpointRiskLast_eq (n a b s : ℕ) :
    fastEndpointRiskLast n a b s = integralEndpointRisk n a b s (Fin.last n) := by
  have he : binomialList n a b = integralMassRow n a b (Fin.last n) := by
    simp [binomialList_eq, integralMassRow, integralCountMass_lastRow]
  rw [fastEndpointRiskLast, roundedEndpointList_eq, he]
  simp [integralMassRow, endpointRiskRow, List.map_ofFn, zipWith_ofFn, integralEndpointRisk]


/-- Endpoint posterior grid risk on an exact row from the count experiment. -/
theorem endpointRiskRow_eq (n a b s : ℕ) (r : Fin (n+1)) :
    endpointRiskRow n s r.val (roundedEndpointList n a b s) (integralMassRow n a b r) =
      integralEndpointRisk n a b s r := by
  rw [roundedEndpointList_eq]
  simp [integralMassRow, endpointRiskRow, List.map_ofFn, zipWith_ofFn, integralEndpointRisk]

theorem binomialList_initial (n a b : ℕ) :
    binomialList n b a = integralMassRow n a b 0 := by
  simp [binomialList_eq, integralMassRow, integralCountMass_startRow]
end Paper.ScalarRisk


