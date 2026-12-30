import Paper.Table1PackedDivide

set_option autoImplicit false

namespace Paper

/-- Bind a computed natural as a numeral before reusing it in a kernel calculation. -/
def withPackedNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

theorem withPackedNat_eq {α : Type} (n : ℕ) (f : ℕ → α) :
    withPackedNat n f = f n := by
  cases n <;> rfl

def packedMersenneFoldCached (B M x : ℕ) : ℕ :=
  withPackedNat x fun product => ((product &&& M)+(product/B)) % M

def packedMersenneMulCached (B M mask shift a b : ℕ) : ℕ :=
  (packedMersenneFoldCached B M (a*b)/shift) &&& mask

theorem packedMersenneFoldCached_eq (w N x : ℕ) :
    packedMersenneFoldCached ((2^w)^N) ((2^w)^N-1) x = packedMersenneReduce w N x := by
  simp only [packedMersenneFoldCached, withPackedNat_eq, packedMersenneReduce]

theorem packedMersenneMulCached_eq (N p l a b : ℕ) :
    packedMersenneMulCached ((2^(p+l))^N) ((2^(p+l))^N-1)
      (packedDigitMask N l (p+l)) (2^p) a b = packedMersenneMultiply N p l a b := by
  simp only [packedMersenneMulCached, packedMersenneFoldCached_eq, packedMersenneMultiply]

def packedMersennePowerCached (B M mask shift pair current count : ℕ) : ℕ :=
  if _h : count = 0 then current else
    withPackedNat (if count % 2 = 0 then current
      else packedMersenneMulCached B M mask shift current pair) fun next =>
      if count/2 = 0 then next else
        withPackedNat (packedMersenneMulCached B M mask shift pair pair) fun square =>
          packedMersennePowerCached B M mask shift square next (count/2)
termination_by count
decreasing_by omega

theorem packedMersennePowerCached_eq (N p l pair current count : ℕ) :
    packedMersennePowerCached ((2^(p+l))^N) ((2^(p+l))^N-1)
      (packedDigitMask N l (p+l)) (2^p) pair current count =
      packedMersennePowerLoop N p l pair current count := by
  induction count using Nat.strong_induction_on generalizing pair current with
  | ind count ih =>
    rw [packedMersennePowerCached, packedMersennePowerLoop]
    by_cases h : count = 0
    · simp only [h, dite_true]
    · simp only [h, dite_false, withPackedNat_eq, packedMersenneMulCached_eq]
      by_cases hHalf : count/2 = 0
      · rw [hHalf, ite_eq_left rfl, packedMersennePowerLoop]
        simp only [dite_true]
      · rw [ite_eq_right hHalf]
        apply ih
        omega

/-- The same packed calculation with strict accumulators and one shared modulus. -/
def packedTable1ObservationStrict (P Q p l n a b : ℕ) (c : ℕ → ℕ → ℕ) : ℕ × ℕ :=
  let w := p+l
  let slots := P*Q
  withPackedNat ((2^w)^slots) fun B =>
  withPackedNat (B-1) fun M =>
  withPackedNat (2^p) fun shift =>
  withPackedNat (packedDigitMask slots l w) fun mask =>
  withPackedNat (packedBlockRowDivide P Q w a b c false) fun row =>
  withPackedNat (packedBlockRowDivide P Q w a b c true) fun reversed =>
  withPackedNat (packedMersenneMulCached B M mask shift row reversed) fun pair =>
  withPackedNat (packedMersennePowerCached B M mask shift pair shift (n/2)) fun z =>
    (z % (2^w-1), packedMersenneFoldCached B M (z*packedBlockScore P Q w) % (2^w))

theorem packedTable1ObservationStrict_eq (P Q p l n a b : ℕ) (c : ℕ → ℕ → ℕ) :
    packedTable1ObservationStrict P Q p l n a b c =
      packedTable1ObservationDivide P Q p l n a b c := by
  simp only [packedTable1ObservationStrict, withPackedNat_eq, packedMersenneFoldCached_eq,
    packedMersenneMulCached_eq, packedMersennePowerCached_eq, packedTable1ObservationDivide,
    packedTable1PowerMersenne, packedBlockScoreNumeratorFold]

end Paper