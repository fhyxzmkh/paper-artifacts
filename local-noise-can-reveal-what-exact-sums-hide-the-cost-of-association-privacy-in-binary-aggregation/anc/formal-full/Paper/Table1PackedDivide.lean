import Paper.Table1PackedFastProof
import Paper.Table1PackedMersenne

set_option autoImplicit false

namespace Paper

/-- Evaluate a sum of weighted powers with the origin shifted in each subinterval. -/
def packedWordRange (B len : ℕ) (c : ℕ → ℕ) : ℕ :=
  if len = 0 then 0 else if len = 1 then c 0 else
    let mid := len / 2
    packedWordRange B mid c + packedWordRange B (len-mid) (fun j => c (mid+j)) * B^mid
termination_by len
decreasing_by all_goals omega

theorem packedWordRange_eq_sum (B len : ℕ) (c : ℕ → ℕ) :
    packedWordRange B len c = ∑ j ∈ Finset.range len, c j * B^j := by
  induction len using Nat.strong_induction_on generalizing c with
  | ind len ih =>
    rw [packedWordRange]
    split_ifs with h0 h1
    · simp [h0]
    · simp [h1]
    · let mid := len/2
      change packedWordRange B mid c +
          packedWordRange B (len-mid) (fun j => c (mid+j)) * B^mid = _
      rw [ih mid (by dsimp [mid]; omega), ih (len-mid) (by dsimp [mid]; omega)]
      have hn : len = mid+(len-mid) := by dsimp [mid]; omega
      conv_rhs => rw [hn]
      rw [Finset.sum_range_add, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      simp only [pow_add]
      ac_rfl

/-- Equal-spacing packing on each count axis without materializing each absolute shift. -/
def packedBlockRowDivide (P Q w a b : ℕ) (c : ℕ → ℕ → ℕ) (negate : Bool) : ℕ :=
  let B := 2^w
  let pack (f : ℕ → ℕ → ℕ) :=
    packedWordRange (B^Q) (a+1) (fun x => packedWordRange (B^P) (b+1) (f x))
  if negate then
    pack (fun x y => if x=a ∧ y=b then 0 else c (a-x) (b-y)) *
      B^(P*Q-(Q*a+P*b)) + c 0 0
  else pack c

theorem packedBlockRowDivide_eq_packedBlockRowFast {P Q a b : ℕ}
    (hSpan : Q*a+P*b < P*Q) (w : ℕ) (c : ℕ → ℕ → ℕ) (negate : Bool) :
    packedBlockRowDivide P Q w a b c negate = packedBlockRowFast P Q w a b c negate := by
  have hPack (f : ℕ → ℕ → ℕ) :
      packedWordRange (((2 : ℕ)^w)^Q) (a+1)
        (fun x => packedWordRange (((2 : ℕ)^w)^P) (b+1) (f x)) =
          packedBlockRow P Q w a b f false := by
    rw [packedBlockRow_eq_sum, packedWordRange_eq_sum,
      ← Fin.sum_univ_eq_sum_range (fun x => packedWordRange (((2 : ℕ)^w)^P) (b+1) (f x) *
        (((2 : ℕ)^w)^Q)^x)]
    apply Finset.sum_congr rfl
    intro x _
    rw [packedWordRange_eq_sum, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro y _
    have hIndex : Q*x.val+P*y.val < P*Q :=
      (Nat.add_le_add (Nat.mul_le_mul_left Q (Nat.lt_succ_iff.mp x.isLt))
        (Nat.mul_le_mul_left P (Nat.lt_succ_iff.mp y.isLt))).trans_lt hSpan
    simp only [packedBlockIndex, Bool.false_eq_true, ite_false, Nat.mod_eq_of_lt hIndex, pow_add, pow_mul]
    ac_rfl
  cases negate
  · exact hPack c
  · simp only [packedBlockRowDivide, packedBlockRowFast, ite_true, hPack, Nat.shiftLeft_eq, pow_mul]

/-- Mersenne reduction can also be used for the score product. -/
def packedBlockScoreNumeratorFold (P Q w z : ℕ) : ℕ :=
  packedMersenneReduce w (P*Q) (z*packedBlockScore P Q w) % (2^w)

theorem packedBlockScoreNumeratorFold_eq (P Q w z : ℕ) :
    packedBlockScoreNumeratorFold P Q w z = packedBlockScoreNumerator P Q w z := by
  simp only [packedBlockScoreNumeratorFold, packedMersenneReduce_eq, packedBlockScoreNumerator]


/-- The two integer observations used in the accuracy certificate. -/
def packedTable1ObservationDivide
    (P Q p l n a b : ℕ) (c : ℕ → ℕ → ℕ) : ℕ × ℕ :=
  let w := p+l
  let z := packedTable1PowerMersenne P Q p l n
    (packedBlockRowDivide P Q w a b c false) (packedBlockRowDivide P Q w a b c true)
  (z % (2^w-1), packedBlockScoreNumeratorFold P Q w z)

theorem packedTable1ObservationDivide_eq {P Q a b : ℕ} (hSpan : Q*a+P*b < P*Q)
    (p l n : ℕ) (c : ℕ → ℕ → ℕ) :
    packedTable1ObservationDivide P Q p l n a b c =
      let w := p+l
      let z := packedTable1PowerMersenne P Q p l n
        (packedBlockRow P Q w a b c false) (packedBlockRowFast P Q w a b c true)
      (z % (2^w-1), packedBlockScoreNumerator P Q w z) := by
  simp only [packedTable1ObservationDivide, packedBlockRowDivide_eq_packedBlockRowFast hSpan,
    packedBlockRowFast, ite_false, Bool.false_eq_true, packedBlockScoreNumeratorFold_eq]
end Paper