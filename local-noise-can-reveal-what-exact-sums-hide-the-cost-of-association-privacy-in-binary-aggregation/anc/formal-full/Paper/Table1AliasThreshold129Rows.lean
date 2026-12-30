import Paper.Table1AliasIntegerBridge
import Paper.Table1AliasThreshold129Integer

set_option autoImplicit false

namespace Paper

def table1Threshold129Budget1Sample1000AliasInput : Table1ThresholdWeights :=
  ⟨129, 67, 55464002213405654539818183437977, 20404066139399312202792960000000, 7450664297334159593182242641834911, 2740946218059307605908520960000000⟩

theorem table1Threshold129Budget1Sample1000_aliasBoundPrecise (p : Table1BlockCounts 65 64 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Threshold129Budget1Sample1000AliasInput.aliasUpperMass 65 64 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (26193/25000) 500 768 +
      table1ChernoffBound p (fun z => z.2.val) (52423/50000) 500 768 ≤
        (38979150854/10^18 : ℝ) := by
  have hC : ∀ z, p z ≤ (Table1AliasInteger.table1Threshold129Budget1Sample1000.numerator z.1.val z.2.val : ℝ)/Table1AliasInteger.table1Threshold129Budget1Sample1000.denominator :=
    (fun z => by
      simpa only [Table1ThresholdWeights.aliasUpperMass_eq_kernel, table1Threshold129Budget1Sample1000AliasInput,
        Table1AliasInteger.table1Threshold129Budget1Sample1000.numerator, Table1AliasInteger.table1Threshold129Budget1Sample1000.denominator] using hUpper z)
  have h1 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.1.val) 500 768
    (A := 26193) (B := 25000) (U := 1035591905714108056) (S := 10^18) (u := 22233801425) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Threshold129Budget1Sample1000.numerator z.1.val z.2.val) (fun z => z.1.val)
      (k := 65) (D := Table1AliasInteger.table1Threshold129Budget1Sample1000.denominator) (U := 1035591905714108056) (S := 10^18)
      Table1AliasInteger.table1Threshold129Budget1Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.1.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_first_eq_kernel] using
          Table1AliasInteger.table1Threshold129Budget1Sample1000.firstMassCertificate))
    Table1AliasInteger.table1Threshold129Budget1Sample1000.firstPowerCertificate
  have h2 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.2.val) 500 768
    (A := 52423) (B := 50000) (U := 1036127964022740162) (S := 10^18) (u := 16745349429) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Threshold129Budget1Sample1000.numerator z.1.val z.2.val) (fun z => z.2.val)
      (k := 64) (D := Table1AliasInteger.table1Threshold129Budget1Sample1000.denominator) (U := 1036127964022740162) (S := 10^18)
      Table1AliasInteger.table1Threshold129Budget1Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.2.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_second_eq_kernel] using
          Table1AliasInteger.table1Threshold129Budget1Sample1000.secondMassCertificate))
    Table1AliasInteger.table1Threshold129Budget1Sample1000.secondPowerCertificate
  exact (add_le_add h1 h2).trans (by norm_num)

theorem table1Threshold129Budget1Sample1000_aliasBound (p : Table1BlockCounts 65 64 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Threshold129Budget1Sample1000AliasInput.aliasUpperMass 65 64 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (26193/25000) 500 768 +
      table1ChernoffBound p (fun z => z.2.val) (52423/50000) 500 768 ≤
        (3897916/10^14 : ℝ) :=
  (table1Threshold129Budget1Sample1000_aliasBoundPrecise p hp hUpper).trans (by norm_num)

def table1Threshold129Budget2Sample1000AliasInput : Table1ThresholdWeights :=
  ⟨129, 69, 3076255541528667345957543001248867654658571414193385863405852529, 416325915020981552512954122962462246012024625561600000000000000, 55512398471569926109957622365536381814823943646405413652976978377921, 7512786170293621440230707350690058990285211934759321600000000000000⟩

theorem table1Threshold129Budget2Sample1000_aliasBoundPrecise (p : Table1BlockCounts 65 64 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Threshold129Budget2Sample1000AliasInput.aliasUpperMass 65 64 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (51529/50000) 500 480 +
      table1ChernoffBound p (fun z => z.2.val) (3222/3125) 500 480 ≤
        (2468759289399446/10^18 : ℝ) := by
  have hC : ∀ z, p z ≤ (Table1AliasInteger.table1Threshold129Budget2Sample1000.numerator z.1.val z.2.val : ℝ)/Table1AliasInteger.table1Threshold129Budget2Sample1000.denominator :=
    (fun z => by
      simpa only [Table1ThresholdWeights.aliasUpperMass_eq_kernel, table1Threshold129Budget2Sample1000AliasInput,
        Table1AliasInteger.table1Threshold129Budget2Sample1000.numerator, Table1AliasInteger.table1Threshold129Budget2Sample1000.denominator] using hUpper z)
  have h1 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.1.val) 500 480
    (A := 51529) (B := 50000) (U := 1014346126587053453) (S := 10^18) (u := 1302856960914286) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Threshold129Budget2Sample1000.numerator z.1.val z.2.val) (fun z => z.1.val)
      (k := 65) (D := Table1AliasInteger.table1Threshold129Budget2Sample1000.denominator) (U := 1014346126587053453) (S := 10^18)
      Table1AliasInteger.table1Threshold129Budget2Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.1.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_first_eq_kernel] using
          Table1AliasInteger.table1Threshold129Budget2Sample1000.firstMassCertificate))
    Table1AliasInteger.table1Threshold129Budget2Sample1000.firstPowerCertificate
  have h2 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.2.val) 500 480
    (A := 3222) (B := 3125) (U := 1014555379959254835) (S := 10^18) (u := 1165902328485160) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Threshold129Budget2Sample1000.numerator z.1.val z.2.val) (fun z => z.2.val)
      (k := 64) (D := Table1AliasInteger.table1Threshold129Budget2Sample1000.denominator) (U := 1014555379959254835) (S := 10^18)
      Table1AliasInteger.table1Threshold129Budget2Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.2.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_second_eq_kernel] using
          Table1AliasInteger.table1Threshold129Budget2Sample1000.secondMassCertificate))
    Table1AliasInteger.table1Threshold129Budget2Sample1000.secondPowerCertificate
  exact (add_le_add h1 h2).trans (by norm_num)

theorem table1Threshold129Budget2Sample1000_aliasBound (p : Table1BlockCounts 65 64 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Threshold129Budget2Sample1000AliasInput.aliasUpperMass 65 64 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (51529/50000) 500 480 +
      table1ChernoffBound p (fun z => z.2.val) (3222/3125) 500 480 ≤
        (246875928940/10^14 : ℝ) :=
  (table1Threshold129Budget2Sample1000_aliasBoundPrecise p hp hUpper).trans (by norm_num)

def table1Threshold129Budget4Sample1000AliasInput : Table1ThresholdWeights :=
  ⟨129, 74, 9463348156785834385974800379356990543542239245843355240624806504439191156046420025042033194583398335963239064307511329295695841, 173327267518057553096592574736593061920047030068596029989828240699569582081197686327096684115394560000000000000000000000000000, 3081626384066359068471313803129605917763489880988109532145542796086825631538991804570075309254414507924942927129122464305909148300282241, 56441956040555099090847693137326385126507435268444952930563915512617046167620792560491523520704518092226560000000000000000000000000000⟩

theorem table1Threshold129Budget4Sample1000_aliasBoundPrecise (p : Table1BlockCounts 65 64 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Threshold129Budget4Sample1000AliasInput.aliasUpperMass 65 64 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (25753/25000) 500 512 +
      table1ChernoffBound p (fun z => z.2.val) (51531/50000) 500 512 ≤
        (1694906655817748/10^18 : ℝ) := by
  have hC : ∀ z, p z ≤ (Table1AliasInteger.table1Threshold129Budget4Sample1000.numerator z.1.val z.2.val : ℝ)/Table1AliasInteger.table1Threshold129Budget4Sample1000.denominator :=
    (fun z => by
      simpa only [Table1ThresholdWeights.aliasUpperMass_eq_kernel, table1Threshold129Budget4Sample1000AliasInput,
        Table1AliasInteger.table1Threshold129Budget4Sample1000.numerator, Table1AliasInteger.table1Threshold129Budget4Sample1000.denominator] using hUpper z)
  have h1 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.1.val) 500 512
    (A := 25753) (B := 25000) (U := 1015091177769823623) (S := 10^18) (u := 901557088810264) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Threshold129Budget4Sample1000.numerator z.1.val z.2.val) (fun z => z.1.val)
      (k := 65) (D := Table1AliasInteger.table1Threshold129Budget4Sample1000.denominator) (U := 1015091177769823623) (S := 10^18)
      Table1AliasInteger.table1Threshold129Budget4Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.1.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_first_eq_kernel] using
          Table1AliasInteger.table1Threshold129Budget4Sample1000.firstMassCertificate))
    Table1AliasInteger.table1Threshold129Budget4Sample1000.firstPowerCertificate
  have h2 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.2.val) 500 512
    (A := 51531) (B := 50000) (U := 1015336037172874272) (S := 10^18) (u := 793349567007484) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Threshold129Budget4Sample1000.numerator z.1.val z.2.val) (fun z => z.2.val)
      (k := 64) (D := Table1AliasInteger.table1Threshold129Budget4Sample1000.denominator) (U := 1015336037172874272) (S := 10^18)
      Table1AliasInteger.table1Threshold129Budget4Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.2.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_second_eq_kernel] using
          Table1AliasInteger.table1Threshold129Budget4Sample1000.secondMassCertificate))
    Table1AliasInteger.table1Threshold129Budget4Sample1000.secondPowerCertificate
  exact (add_le_add h1 h2).trans (by norm_num)

theorem table1Threshold129Budget4Sample1000_aliasBound (p : Table1BlockCounts 65 64 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Threshold129Budget4Sample1000AliasInput.aliasUpperMass 65 64 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (25753/25000) 500 512 +
      table1ChernoffBound p (fun z => z.2.val) (51531/50000) 500 512 ≤
        (169490665582/10^14 : ℝ) :=
  (table1Threshold129Budget4Sample1000_aliasBoundPrecise p hp hUpper).trans (by norm_num)

end Paper
