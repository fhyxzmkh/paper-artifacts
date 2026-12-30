import Paper.Table1AliasIntegerBridge
import Paper.Table1AliasPair65Integer

set_option autoImplicit false

namespace Paper

theorem table1Pair65Budget1Sample1000_aliasBoundPrecise (p : Table1BlockCounts 33 32 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ (Table1AliasInteger.table1Pair65Budget1Sample1000.numerator z.1.val z.2.val : ℝ)/Table1AliasInteger.table1Pair65Budget1Sample1000.denominator) :
    table1ChernoffBound p (fun z => z.1.val) (106221/100000) 500 512 +
      table1ChernoffBound p (fun z => z.2.val) (21283/20000) 500 512 ≤
        (395881222158/10^18 : ℝ) := by
  have hC : ∀ z, p z ≤ (Table1AliasInteger.table1Pair65Budget1Sample1000.numerator z.1.val z.2.val : ℝ)/Table1AliasInteger.table1Pair65Budget1Sample1000.denominator :=
    hUpper
  have h1 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.1.val) 500 512
    (A := 106221) (B := 100000) (U := 1030432561061475653) (S := 10^18) (u := 246093056627) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Pair65Budget1Sample1000.numerator z.1.val z.2.val) (fun z => z.1.val)
      (k := 33) (D := Table1AliasInteger.table1Pair65Budget1Sample1000.denominator) (U := 1030432561061475653) (S := 10^18)
      Table1AliasInteger.table1Pair65Budget1Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.1.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_first_eq_kernel] using
          Table1AliasInteger.table1Pair65Budget1Sample1000.firstMassCertificate))
    Table1AliasInteger.table1Pair65Budget1Sample1000.firstPowerCertificate
  have h2 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.2.val) 500 512
    (A := 21283) (B := 20000) (U := 1031335133675201787) (S := 10^18) (u := 149788165531) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Pair65Budget1Sample1000.numerator z.1.val z.2.val) (fun z => z.2.val)
      (k := 32) (D := Table1AliasInteger.table1Pair65Budget1Sample1000.denominator) (U := 1031335133675201787) (S := 10^18)
      Table1AliasInteger.table1Pair65Budget1Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.2.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_second_eq_kernel] using
          Table1AliasInteger.table1Pair65Budget1Sample1000.secondMassCertificate))
    Table1AliasInteger.table1Pair65Budget1Sample1000.secondPowerCertificate
  exact (add_le_add h1 h2).trans (by norm_num)

theorem table1Pair65Budget1Sample1000_aliasBound (p : Table1BlockCounts 33 32 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ (Table1AliasInteger.table1Pair65Budget1Sample1000.numerator z.1.val z.2.val : ℝ)/Table1AliasInteger.table1Pair65Budget1Sample1000.denominator) :
    table1ChernoffBound p (fun z => z.1.val) (106221/100000) 500 512 +
      table1ChernoffBound p (fun z => z.2.val) (21283/20000) 500 512 ≤
        (39588123/10^14 : ℝ) :=
  (table1Pair65Budget1Sample1000_aliasBoundPrecise p hp hUpper).trans (by norm_num)

theorem table1Pair65Budget2Sample1000_aliasBoundPrecise (p : Table1BlockCounts 33 32 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ (Table1AliasInteger.table1Pair65Budget2Sample1000.numerator z.1.val z.2.val : ℝ)/Table1AliasInteger.table1Pair65Budget2Sample1000.denominator) :
    table1ChernoffBound p (fun z => z.1.val) (21253/20000) 500 512 +
      table1ChernoffBound p (fun z => z.2.val) (106461/100000) 500 512 ≤
        (355421878144/10^18 : ℝ) := by
  have hC : ∀ z, p z ≤ (Table1AliasInteger.table1Pair65Budget2Sample1000.numerator z.1.val z.2.val : ℝ)/Table1AliasInteger.table1Pair65Budget2Sample1000.denominator :=
    hUpper
  have h1 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.1.val) 500 512
    (A := 21253) (B := 20000) (U := 1030650210185606793) (S := 10^18) (u := 221244172681) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Pair65Budget2Sample1000.numerator z.1.val z.2.val) (fun z => z.1.val)
      (k := 33) (D := Table1AliasInteger.table1Pair65Budget2Sample1000.denominator) (U := 1030650210185606793) (S := 10^18)
      Table1AliasInteger.table1Pair65Budget2Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.1.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_first_eq_kernel] using
          Table1AliasInteger.table1Pair65Budget2Sample1000.firstMassCertificate))
    Table1AliasInteger.table1Pair65Budget2Sample1000.firstPowerCertificate
  have h2 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.2.val) 500 512
    (A := 106461) (B := 100000) (U := 1031564563965011308) (S := 10^18) (u := 134177705463) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Pair65Budget2Sample1000.numerator z.1.val z.2.val) (fun z => z.2.val)
      (k := 32) (D := Table1AliasInteger.table1Pair65Budget2Sample1000.denominator) (U := 1031564563965011308) (S := 10^18)
      Table1AliasInteger.table1Pair65Budget2Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.2.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_second_eq_kernel] using
          Table1AliasInteger.table1Pair65Budget2Sample1000.secondMassCertificate))
    Table1AliasInteger.table1Pair65Budget2Sample1000.secondPowerCertificate
  exact (add_le_add h1 h2).trans (by norm_num)

theorem table1Pair65Budget2Sample1000_aliasBound (p : Table1BlockCounts 33 32 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ (Table1AliasInteger.table1Pair65Budget2Sample1000.numerator z.1.val z.2.val : ℝ)/Table1AliasInteger.table1Pair65Budget2Sample1000.denominator) :
    table1ChernoffBound p (fun z => z.1.val) (21253/20000) 500 512 +
      table1ChernoffBound p (fun z => z.2.val) (106461/100000) 500 512 ≤
        (35542188/10^14 : ℝ) :=
  (table1Pair65Budget2Sample1000_aliasBoundPrecise p hp hUpper).trans (by norm_num)

theorem table1Pair65Budget4Sample1000_aliasBoundPrecise (p : Table1BlockCounts 33 32 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ (Table1AliasInteger.table1Pair65Budget4Sample1000.numerator z.1.val z.2.val : ℝ)/Table1AliasInteger.table1Pair65Budget4Sample1000.denominator) :
    table1ChernoffBound p (fun z => z.1.val) (53213/50000) 500 512 +
      table1ChernoffBound p (fun z => z.2.val) (53313/50000) 500 512 ≤
        (242810844661/10^18 : ℝ) := by
  have hC : ∀ z, p z ≤ (Table1AliasInteger.table1Pair65Budget4Sample1000.numerator z.1.val z.2.val : ℝ)/Table1AliasInteger.table1Pair65Budget4Sample1000.denominator :=
    hUpper
  have h1 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.1.val) 500 512
    (A := 53213) (B := 50000) (U := 1031472757444669076) (S := 10^18) (u := 151868748097) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Pair65Budget4Sample1000.numerator z.1.val z.2.val) (fun z => z.1.val)
      (k := 33) (D := Table1AliasInteger.table1Pair65Budget4Sample1000.denominator) (U := 1031472757444669076) (S := 10^18)
      Table1AliasInteger.table1Pair65Budget4Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.1.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_first_eq_kernel] using
          Table1AliasInteger.table1Pair65Budget4Sample1000.firstMassCertificate))
    Table1AliasInteger.table1Pair65Budget4Sample1000.firstPowerCertificate
  have h2 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.2.val) 500 512
    (A := 53313) (B := 50000) (U := 1032398350549888919) (S := 10^18) (u := 90942096564) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Pair65Budget4Sample1000.numerator z.1.val z.2.val) (fun z => z.2.val)
      (k := 32) (D := Table1AliasInteger.table1Pair65Budget4Sample1000.denominator) (U := 1032398350549888919) (S := 10^18)
      Table1AliasInteger.table1Pair65Budget4Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.2.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_second_eq_kernel] using
          Table1AliasInteger.table1Pair65Budget4Sample1000.secondMassCertificate))
    Table1AliasInteger.table1Pair65Budget4Sample1000.secondPowerCertificate
  exact (add_le_add h1 h2).trans (by norm_num)

theorem table1Pair65Budget4Sample1000_aliasBound (p : Table1BlockCounts 33 32 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ (Table1AliasInteger.table1Pair65Budget4Sample1000.numerator z.1.val z.2.val : ℝ)/Table1AliasInteger.table1Pair65Budget4Sample1000.denominator) :
    table1ChernoffBound p (fun z => z.1.val) (53213/50000) 500 512 +
      table1ChernoffBound p (fun z => z.2.val) (53313/50000) 500 512 ≤
        (24281085/10^14 : ℝ) :=
  (table1Pair65Budget4Sample1000_aliasBoundPrecise p hp hUpper).trans (by norm_num)

end Paper
