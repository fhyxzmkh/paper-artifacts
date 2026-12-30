import Paper.FiniteRiskPackedRows

set_option autoImplicit false

namespace Paper.ScalarRisk

/-- Start the exact row recurrence at an arbitrary count. The bit width is
selected from the full integer count mass and fits every coefficient. -/
def packedIntegralMassRow (n a b : ℕ) (r : Fin (n+1)) : List ℕ :=
  unpackCountRow n a b (((a+b)^n).log2+1) r

theorem packedIntegralMassRow_eq (n a b : ℕ) (r : Fin (n+1)) :
    packedIntegralMassRow n a b r = integralMassRow n a b r :=
  unpackCountRow_eq _ _ _ _ Nat.lt_log2_self (Nat.succ_pos _) r

/-- The radix quotient and remainder recover the exact count coefficient. -/
theorem packedIntegralStartValue_digit_eq (n a b width : ℕ) (r k : Fin (n+1))
    (hWidth : (a+b)^n < 2^width) (hWidthPos : 0 < width) :
    (packedCountRow n a b width r.val / (2^width)^k.val) % 2^width =
      integralCountMass n a b r k := by
  rw [← packedDigit_eq]
  exact packedCountRow_eq n a b width hWidth hWidthPos r k

end Paper.ScalarRisk