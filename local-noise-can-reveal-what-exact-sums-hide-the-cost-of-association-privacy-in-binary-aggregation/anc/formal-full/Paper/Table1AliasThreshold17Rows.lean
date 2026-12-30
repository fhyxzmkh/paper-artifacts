import Paper.Table1AliasIntegerBridge
import Paper.Table1AliasThreshold17MoreInteger

set_option autoImplicit false

namespace Paper

def table1Threshold17Budget2Sample1000AliasInput : Table1ThresholdWeights :=
  ⟨17, 11, 3076255541528667345957543001248867654658571414193385863405852529, 416325915020981552512954122962462246012024625561600000000000000, 55512398471569926109957622365536381814823943646405413652976978377921, 7512786170293621440230707350690058990285211934759321600000000000000⟩

theorem table1Threshold17Budget2Sample1000_aliasBoundPrecise (p : Table1BlockCounts 9 8 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Threshold17Budget2Sample1000AliasInput.aliasUpperMass 9 8 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (55387/50000) 500 256 +
      table1ChernoffBound p (fun z => z.2.val) (56127/50000) 500 256 ≤
        (2439738325872/10^18 : ℝ) := by
  have hC : ∀ z, p z ≤ (Table1AliasInteger.table1Threshold17Budget2Sample1000.numerator z.1.val z.2.val : ℝ)/Table1AliasInteger.table1Threshold17Budget2Sample1000.denominator :=
    (fun z => by
      simpa only [Table1ThresholdWeights.aliasUpperMass_eq_kernel, table1Threshold17Budget2Sample1000AliasInput,
        Table1AliasInteger.table1Threshold17Budget2Sample1000.numerator, Table1AliasInteger.table1Threshold17Budget2Sample1000.denominator] using hUpper z)
  have h1 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.1.val) 500 256
    (A := 55387) (B := 50000) (U := 1025183372958557152) (S := 10^18) (u := 2116997682063) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Threshold17Budget2Sample1000.numerator z.1.val z.2.val) (fun z => z.1.val)
      (k := 9) (D := Table1AliasInteger.table1Threshold17Budget2Sample1000.denominator) (U := 1025183372958557152) (S := 10^18)
      Table1AliasInteger.table1Threshold17Budget2Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.1.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_first_eq_kernel] using
          Table1AliasInteger.table1Threshold17Budget2Sample1000.firstMassCertificate))
    Table1AliasInteger.table1Threshold17Budget2Sample1000.firstPowerCertificate
  have h2 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.2.val) 500 256
    (A := 56127) (B := 50000) (U := 1028297978221446383) (S := 10^18) (u := 322740643809) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Threshold17Budget2Sample1000.numerator z.1.val z.2.val) (fun z => z.2.val)
      (k := 8) (D := Table1AliasInteger.table1Threshold17Budget2Sample1000.denominator) (U := 1028297978221446383) (S := 10^18)
      Table1AliasInteger.table1Threshold17Budget2Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.2.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_second_eq_kernel] using
          Table1AliasInteger.table1Threshold17Budget2Sample1000.secondMassCertificate))
    Table1AliasInteger.table1Threshold17Budget2Sample1000.secondPowerCertificate
  exact (add_le_add h1 h2).trans (by norm_num)

theorem table1Threshold17Budget2Sample1000_aliasBound (p : Table1BlockCounts 9 8 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Threshold17Budget2Sample1000AliasInput.aliasUpperMass 9 8 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (55387/50000) 500 256 +
      table1ChernoffBound p (fun z => z.2.val) (56127/50000) 500 256 ≤
        (243973833/10^14 : ℝ) :=
  (table1Threshold17Budget2Sample1000_aliasBoundPrecise p hp hUpper).trans (by norm_num)

def table1Threshold17Budget4Sample1000AliasInput : Table1ThresholdWeights :=
  ⟨17, 12, 9463348156785834385974800379356990543542239245843355240624806504439191156046420025042033194583398335963239064307511329295695841, 173327267518057553096592574736593061920047030068596029989828240699569582081197686327096684115394560000000000000000000000000000, 3081626384066359068471313803129605917763489880988109532145542796086825631538991804570075309254414507924942927129122464305909148300282241, 56441956040555099090847693137326385126507435268444952930563915512617046167620792560491523520704518092226560000000000000000000000000000⟩

theorem table1Threshold17Budget4Sample1000_aliasBoundPrecise (p : Table1BlockCounts 9 8 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Threshold17Budget4Sample1000AliasInput.aliasUpperMass 9 8 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (11289/10000) 500 256 +
      table1ChernoffBound p (fun z => z.2.val) (114539/100000) 500 256 ≤
        (167888579789/10^18 : ℝ) := by
  have hC : ∀ z, p z ≤ (Table1AliasInteger.table1Threshold17Budget4Sample1000.numerator z.1.val z.2.val : ℝ)/Table1AliasInteger.table1Threshold17Budget4Sample1000.denominator :=
    (fun z => by
      simpa only [Table1ThresholdWeights.aliasUpperMass_eq_kernel, table1Threshold17Budget4Sample1000AliasInput,
        Table1AliasInteger.table1Threshold17Budget4Sample1000.numerator, Table1AliasInteger.table1Threshold17Budget4Sample1000.denominator] using hUpper z)
  have h1 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.1.val) 500 256
    (A := 11289) (B := 10000) (U := 1029689449151425569) (S := 10^18) (u := 149403321263) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Threshold17Budget4Sample1000.numerator z.1.val z.2.val) (fun z => z.1.val)
      (k := 9) (D := Table1AliasInteger.table1Threshold17Budget4Sample1000.denominator) (U := 1029689449151425569) (S := 10^18)
      Table1AliasInteger.table1Threshold17Budget4Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.1.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_first_eq_kernel] using
          Table1AliasInteger.table1Threshold17Budget4Sample1000.firstMassCertificate))
    Table1AliasInteger.table1Threshold17Budget4Sample1000.firstPowerCertificate
  have h2 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.2.val) 500 256
    (A := 114539) (B := 100000) (U := 1033036639558935777) (S := 10^18) (u := 18485258526) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Threshold17Budget4Sample1000.numerator z.1.val z.2.val) (fun z => z.2.val)
      (k := 8) (D := Table1AliasInteger.table1Threshold17Budget4Sample1000.denominator) (U := 1033036639558935777) (S := 10^18)
      Table1AliasInteger.table1Threshold17Budget4Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.2.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_second_eq_kernel] using
          Table1AliasInteger.table1Threshold17Budget4Sample1000.secondMassCertificate))
    Table1AliasInteger.table1Threshold17Budget4Sample1000.secondPowerCertificate
  exact (add_le_add h1 h2).trans (by norm_num)

theorem table1Threshold17Budget4Sample1000_aliasBound (p : Table1BlockCounts 9 8 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Threshold17Budget4Sample1000AliasInput.aliasUpperMass 9 8 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (11289/10000) 500 256 +
      table1ChernoffBound p (fun z => z.2.val) (114539/100000) 500 256 ≤
        (16788858/10^14 : ℝ) :=
  (table1Threshold17Budget4Sample1000_aliasBoundPrecise p hp hUpper).trans (by norm_num)

end Paper
