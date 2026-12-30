import Paper.FiniteRiskRowRecurrence

set_option autoImplicit false

namespace Paper.ScalarRisk

/-- Integer lower weights for a binomial count at scale S, rounded down after
each Bernoulli trial. The list includes every count from zero through m. -/
def binomialFloorList (m a b S : ℕ) : List ℕ :=
  match m with
  | 0 => [S]
  | m+1 =>
    let xs := binomialFloorList m a b S
    List.zipWith (fun old current => (a*old+b*current)/(a+b)) (0::xs) (xs++[0])

theorem binomialFloorList_length (m a b S : ℕ) :
    (binomialFloorList m a b S).length = m+1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [binomialFloorList, List.length_zipWith, ih]

private theorem zipWith_getD_zero (f : ℕ → ℕ → ℕ) (hZero : f 0 0 = 0)
    (xs ys : List ℕ) (h : xs.length = ys.length) (k : ℕ) :
    (List.zipWith f xs ys)[k]?.getD 0 = f (xs[k]?.getD 0) (ys[k]?.getD 0) := by
  induction xs generalizing ys k with
  | nil =>
    cases ys with
    | nil => simp [hZero]
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      cases k with
      | zero => rfl
      | succ k => exact ih ys (by simpa using h) k

private theorem append_zero_getD (xs : List ℕ) (k : ℕ) :
    (xs++[0])[k]?.getD 0 = xs[k]?.getD 0 := by
  induction xs generalizing k with
  | nil => cases k <;> simp
  | cons x xs ih => cases k <;> simp [ih]

private theorem binomialFloorList_next (m a b S k : ℕ) :
    (binomialFloorList (m+1) a b S)[k]?.getD 0 =
      (a*((0::binomialFloorList m a b S)[k]?.getD 0) +
        b*((binomialFloorList m a b S)[k]?.getD 0))/(a+b) := by
  rw [binomialFloorList, zipWith_getD_zero _ (by simp), append_zero_getD]
  simp

private theorem scale_mul_floor_le (m a b x y : ℕ) :
    (a+b)^(m+1)*((a*x+b*y)/(a+b)) ≤ a*((a+b)^m*x)+b*((a+b)^m*y) := by
  rw [pow_succ, mul_assoc]
  have h : (a+b)*((a*x+b*y)/(a+b)) ≤ a*x+b*y := by
    rw [Nat.mul_comm (a+b)]
    exact Nat.div_mul_le_self _ _
  exact (Nat.mul_le_mul_left _ h).trans_eq (by ring)

/-- After undoing the common denominator, every rounded weight lower bounds
the exact binomial coefficient at scale S. -/
theorem binomialFloorList_le (m a b S k : ℕ) :
    (a+b)^m * ((binomialFloorList m a b S)[k]?.getD 0) ≤
      S * binomialNumerator m a b k := by
  induction m generalizing k with
  | zero =>
    cases k <;> simp [binomialFloorList, binomialNumerator]
  | succ m ih =>
    rw [binomialFloorList_next]
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.getD_some]
      apply (scale_mul_floor_le m a b 0 _).trans
      simp only [mul_zero, zero_add]
      rw [binomialNumerator_succ_zero, Nat.mul_left_comm S b]
      exact Nat.mul_le_mul_left _ (ih 0)
    | succ k =>
      simp only [List.getElem?_cons_succ]
      apply (scale_mul_floor_le m a b _ _).trans
      rw [binomialNumerator_succ_succ, Nat.mul_add, Nat.mul_left_comm S a, Nat.mul_left_comm S b]
      exact (Nat.add_le_add (Nat.mul_le_mul_left a (ih k))
        (Nat.mul_le_mul_left b (ih (k+1)))).trans_eq (Nat.add_comm _ _)

theorem binomialFloorList_eq_ofFn (m a b S : ℕ) :
    binomialFloorList m a b S = List.ofFn
      (fun i : Fin (m+1) => (binomialFloorList m a b S)[i.val]?.getD 0) := by
  let xs := binomialFloorList m a b S
  have h := binomialFloorList_length m a b S
  change xs.length = m+1 at h
  change xs = List.ofFn (fun i : Fin (m+1) => xs[i.val]?.getD 0)
  rw [← h]
  exact List.ofFn_getElem.symm.trans (congrArg List.ofFn (by
    funext i
    rw [List.getElem?_eq_getElem i.isLt]
    rfl))

end Paper.ScalarRisk