import Paper.FiniteRiskFloorEvaluator

set_option autoImplicit false

namespace Paper.ScalarRisk

/-- Continue the floor-binomial recurrence from a starting row already computed. -/
def binomialFloorRowsFrom (a b : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | l+1, xs => xs :: binomialFloorRowsFrom a b l
      (List.zipWith (fun old current => (a*old+b*current)/(a+b)) (0::xs) (xs++[0]))

theorem binomialFloorRowsFrom_eq (a b S i l : ℕ) :
    binomialFloorRowsFrom a b l (binomialFloorList i a b S) =
      List.ofFn (fun j : Fin l => binomialFloorList (i+j.val) a b S) := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih =>
    rw [binomialFloorRowsFrom, List.ofFn_succ]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
    change binomialFloorList i a b S ::
      binomialFloorRowsFrom a b l (binomialFloorList (i+1) a b S) = _
    rw [ih]
    congr 1
    apply congrArg List.ofFn
    funext j
    rw [Nat.add_assoc, Nat.add_comm 1]

private theorem reverse_ofFn_eq {α : Type*} {l : ℕ} (f : Fin l → α) :
    (List.ofFn f).reverse = List.ofFn (fun j => f j.rev) := by
  apply List.ext_getElem
  · simp
  · intro k hk₁ hk₂
    simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev]
    omega

/-- Start each binomial factor once per chunk. The second sequence is reversed
because its trial count decreases as the first count increases. -/
def floorCountRowsShared (n a b S width i l : ℕ) : List (List ℕ) :=
  let xs := binomialFloorRowsFrom a b l (binomialFloorList i a b S)
  let ys := binomialFloorRowsFrom b a l (binomialFloorList (n-(i+l-1)) b a S)
  List.zipWith (floorPackedRow n width) xs ys.reverse

theorem floorCountRowsShared_eq (n a b S width i l : ℕ) (h : i+l ≤ n+1) :
    floorCountRowsShared n a b S width i l =
      List.ofFn (fun j : Fin l => floorCountRow n a b S width ⟨i+j.val, by omega⟩) := by
  simp only [floorCountRowsShared, binomialFloorRowsFrom_eq, reverse_ofFn_eq, zipWith_ofFn]
  apply congrArg List.ofFn
  funext j
  unfold floorCountRow
  have hRight : n-(i+l-1)+j.rev.val = n-(i+j.val) := by
    simp only [Fin.val_rev]
    have := j.isLt
    omega
  rw [hRight]

/-- Evaluate the same integer risk comparisons over a chunk with shared factor rows. -/
def floorCountUpperRangeShared (n a b S width s den hi i l : ℕ) (grid : List ℕ) : Bool :=
  let rows := floorCountRowsShared n a b S width i l
  let bound := ((n : ℤ)*s)^2
  (List.zipWith (fun (row : List ℕ) (r : ℕ) =>
    decide ((endpointRiskRow n s r grid row + (↑(S^2-row.sum) : ℤ)*bound)*den ≤
      (hi : ℤ)*(S : ℤ)^2*bound)) rows (List.ofFn fun j : Fin l => i+j.val)).all id

theorem floorCountUpperRangeShared_eq (n a b S width s den hi i l : ℕ) (grid : List ℕ)
    (h : i+l ≤ n+1) :
    floorCountUpperRangeShared n a b S width s den hi i l grid =
      floorCountUpperRange n a b S width s den hi i l grid := by
  unfold floorCountUpperRangeShared floorCountUpperRange
  simp only [floorCountRowsShared_eq _ _ _ _ _ _ _ h, zipWith_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext j
  have hj : i+j.val < n+1 := by have := j.isLt; omega
  simp only [floorCountRiskUpper, Nat.mod_eq_of_lt hj]

end Paper.ScalarRisk