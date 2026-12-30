import Paper.FiniteRiskRowEvaluator

set_option autoImplicit false

namespace Paper.ScalarRisk

private theorem binomialNumerator_next_div (n a b k : ℕ) (hb : 0 < b) :
    binomialNumerator n a b k * (n-k) * a / ((k+1)*b) =
      binomialNumerator n a b (k+1) := by
  by_cases hk : k < n
  · have hExp : n-k = n-(k+1)+1 := by omega
    have he : binomialNumerator n a b k * (n-k) * a =
        binomialNumerator n a b (k+1)*((k+1)*b) := by
      calc
        _ = (n.choose k*(n-k))*(a^k*a)*(b^(n-(k+1))*b) := by
          unfold binomialNumerator
          rw [hExp, pow_succ b]
          ring
        _ = _ := by
          rw [← Nat.choose_succ_right_eq, binomialNumerator, pow_succ a]
          ring
    rw [he, Nat.mul_div_cancel _ (Nat.mul_pos (Nat.succ_pos _) hb)]
  · have hSub : n-k = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hk)
    simp [hSub, binomialNumerator, Nat.choose_eq_zero_of_lt (show n < k+1 by omega)]

private def exactBinomialScanFrom (n a b : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | l+1, k, v => v :: exactBinomialScanFrom n a b l (k+1) (v*(n-k)*a/((k+1)*b))

private theorem exactBinomialScanFrom_eq (n a b l k : ℕ) (hb : 0 < b) :
    exactBinomialScanFrom n a b l k (binomialNumerator n a b k) =
      List.ofFn (fun j : Fin l => binomialNumerator n a b (k+j.val)) := by
  induction l generalizing k with
  | zero => rfl
  | succ l ih =>
    rw [exactBinomialScanFrom, List.ofFn_succ, binomialNumerator_next_div n a b k hb, ih]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
    congr 1
    apply congrArg List.ofFn
    funext j
    rw [Nat.add_assoc, Nat.add_comm 1]

/-- Generate the exact binomial row using a single initial power and an exact
natural division at each successive count. -/
def exactBinomialScan (n a b : ℕ) : List ℕ :=
  exactBinomialScanFrom n a b (n+1) 0 (b^n)

theorem exactBinomialScan_eq (n a b : ℕ) (hb : 0 < b) :
    exactBinomialScan n a b = binomialList n a b := by
  have hStart : b^n = binomialNumerator n a b 0 := by simp [binomialNumerator]
  rw [exactBinomialScan, hStart, exactBinomialScanFrom_eq n a b _ 0 hb, binomialList_eq]
  simp only [Nat.zero_add]

def scannedEndpointGrid (n a b s : ℕ) : List ℕ :=
  List.zipWith (fun x y => s*y/(x+y)) (exactBinomialScan n b a) (exactBinomialScan n a b)

theorem scannedEndpointGrid_eq (n a b s : ℕ) (ha : 0 < a) (hb : 0 < b) :
    scannedEndpointGrid n a b s = roundedEndpointList n a b s := by
  rw [scannedEndpointGrid, exactBinomialScan_eq n b a ha, exactBinomialScan_eq n a b hb]
  rfl

end Paper.ScalarRisk