import Paper.Table1AliasIntegerBridge
import Paper.Table1AliasThreshold65Integer

set_option autoImplicit false

namespace Paper

def table1Threshold65Budget1Sample1000AliasInput : Table1ThresholdWeights :=
  ⟨65, 35, 55464002213405654539818183437977, 20404066139399312202792960000000, 7450664297334159593182242641834911, 2740946218059307605908520960000000⟩

theorem table1Threshold65Budget1Sample1000_aliasBoundPrecise (p : Table1BlockCounts 33 32 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Threshold65Budget1Sample1000AliasInput.aliasUpperMass 33 32 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (106093/100000) 500 512 +
      table1ChernoffBound p (fun z => z.2.val) (6643/6250) 500 512 ≤
        (546880487640/10^18 : ℝ) := by
  have hC : ∀ z, p z ≤ (Table1AliasInteger.table1Threshold65Budget1Sample1000.numerator z.1.val z.2.val : ℝ)/Table1AliasInteger.table1Threshold65Budget1Sample1000.denominator :=
    (fun z => by
      simpa only [Table1ThresholdWeights.aliasUpperMass_eq_kernel, table1Threshold65Budget1Sample1000AliasInput,
        Table1AliasInteger.table1Threshold65Budget1Sample1000.numerator, Table1AliasInteger.table1Threshold65Budget1Sample1000.denominator] using hUpper z)
  have h1 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.1.val) 500 512
    (A := 106093) (B := 100000) (U := 1029826599360388035) (S := 10^18) (u := 339998232976) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Threshold65Budget1Sample1000.numerator z.1.val z.2.val) (fun z => z.1.val)
      (k := 33) (D := Table1AliasInteger.table1Threshold65Budget1Sample1000.denominator) (U := 1029826599360388035) (S := 10^18)
      Table1AliasInteger.table1Threshold65Budget1Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.1.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_first_eq_kernel] using
          Table1AliasInteger.table1Threshold65Budget1Sample1000.firstMassCertificate))
    Table1AliasInteger.table1Threshold65Budget1Sample1000.firstPowerCertificate
  have h2 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.2.val) 500 512
    (A := 6643) (B := 6250) (U := 1030740268570363137) (S := 10^18) (u := 206882254664) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Threshold65Budget1Sample1000.numerator z.1.val z.2.val) (fun z => z.2.val)
      (k := 32) (D := Table1AliasInteger.table1Threshold65Budget1Sample1000.denominator) (U := 1030740268570363137) (S := 10^18)
      Table1AliasInteger.table1Threshold65Budget1Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.2.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_second_eq_kernel] using
          Table1AliasInteger.table1Threshold65Budget1Sample1000.secondMassCertificate))
    Table1AliasInteger.table1Threshold65Budget1Sample1000.secondPowerCertificate
  exact (add_le_add h1 h2).trans (by norm_num)

theorem table1Threshold65Budget1Sample1000_aliasBound (p : Table1BlockCounts 33 32 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Threshold65Budget1Sample1000AliasInput.aliasUpperMass 33 32 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (106093/100000) 500 512 +
      table1ChernoffBound p (fun z => z.2.val) (6643/6250) 500 512 ≤
        (54688049/10^14 : ℝ) :=
  (table1Threshold65Budget1Sample1000_aliasBoundPrecise p hp hUpper).trans (by norm_num)

def table1Threshold65Budget2Sample1000AliasInput : Table1ThresholdWeights :=
  ⟨65, 36, 3076255541528667345957543001248867654658571414193385863405852529, 416325915020981552512954122962462246012024625561600000000000000, 55512398471569926109957622365536381814823943646405413652976978377921, 7512786170293621440230707350690058990285211934759321600000000000000⟩

theorem table1Threshold65Budget2Sample1000_aliasBoundPrecise (p : Table1BlockCounts 33 32 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Threshold65Budget2Sample1000AliasInput.aliasUpperMass 33 32 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (106347/100000) 500 512 +
      table1ChernoffBound p (fun z => z.2.val) (53271/50000) 500 512 ≤
        (288299561396/10^18 : ℝ) := by
  have hC : ∀ z, p z ≤ (Table1AliasInteger.table1Threshold65Budget2Sample1000.numerator z.1.val z.2.val : ℝ)/Table1AliasInteger.table1Threshold65Budget2Sample1000.denominator :=
    (fun z => by
      simpa only [Table1ThresholdWeights.aliasUpperMass_eq_kernel, table1Threshold65Budget2Sample1000AliasInput,
        Table1AliasInteger.table1Threshold65Budget2Sample1000.numerator, Table1AliasInteger.table1Threshold65Budget2Sample1000.denominator] using hUpper z)
  have h1 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.1.val) 500 512
    (A := 106347) (B := 100000) (U := 1031032622787366660) (S := 10^18) (u := 179435751422) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Threshold65Budget2Sample1000.numerator z.1.val z.2.val) (fun z => z.1.val)
      (k := 33) (D := Table1AliasInteger.table1Threshold65Budget2Sample1000.denominator) (U := 1031032622787366660) (S := 10^18)
      Table1AliasInteger.table1Threshold65Budget2Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.1.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_first_eq_kernel] using
          Table1AliasInteger.table1Threshold65Budget2Sample1000.firstMassCertificate))
    Table1AliasInteger.table1Threshold65Budget2Sample1000.firstPowerCertificate
  have h2 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.2.val) 500 512
    (A := 53271) (B := 50000) (U := 1031936686603450127) (S := 10^18) (u := 108863809974) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Threshold65Budget2Sample1000.numerator z.1.val z.2.val) (fun z => z.2.val)
      (k := 32) (D := Table1AliasInteger.table1Threshold65Budget2Sample1000.denominator) (U := 1031936686603450127) (S := 10^18)
      Table1AliasInteger.table1Threshold65Budget2Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.2.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_second_eq_kernel] using
          Table1AliasInteger.table1Threshold65Budget2Sample1000.secondMassCertificate))
    Table1AliasInteger.table1Threshold65Budget2Sample1000.secondPowerCertificate
  exact (add_le_add h1 h2).trans (by norm_num)

theorem table1Threshold65Budget2Sample1000_aliasBound (p : Table1BlockCounts 33 32 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Threshold65Budget2Sample1000AliasInput.aliasUpperMass 33 32 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (106347/100000) 500 512 +
      table1ChernoffBound p (fun z => z.2.val) (53271/50000) 500 512 ≤
        (28829957/10^14 : ℝ) :=
  (table1Threshold65Budget2Sample1000_aliasBoundPrecise p hp hUpper).trans (by norm_num)

def table1Threshold65Budget4Sample1000AliasInput : Table1ThresholdWeights :=
  ⟨65, 39, 9463348156785834385974800379356990543542239245843355240624806504439191156046420025042033194583398335963239064307511329295695841, 173327267518057553096592574736593061920047030068596029989828240699569582081197686327096684115394560000000000000000000000000000, 3081626384066359068471313803129605917763489880988109532145542796086825631538991804570075309254414507924942927129122464305909148300282241, 56441956040555099090847693137326385126507435268444952930563915512617046167620792560491523520704518092226560000000000000000000000000000⟩

theorem table1Threshold65Budget4Sample1000_aliasBoundPrecise (p : Table1BlockCounts 33 32 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Threshold65Budget4Sample1000AliasInput.aliasUpperMass 33 32 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (106459/100000) 500 512 +
      table1ChernoffBound p (fun z => z.2.val) (5333/5000) 500 512 ≤
        (219785004038/10^18 : ℝ) := by
  have hC : ∀ z, p z ≤ (Table1AliasInteger.table1Threshold65Budget4Sample1000.numerator z.1.val z.2.val : ℝ)/Table1AliasInteger.table1Threshold65Budget4Sample1000.denominator :=
    (fun z => by
      simpa only [Table1ThresholdWeights.aliasUpperMass_eq_kernel, table1Threshold65Budget4Sample1000AliasInput,
        Table1AliasInteger.table1Threshold65Budget4Sample1000.numerator, Table1AliasInteger.table1Threshold65Budget4Sample1000.denominator] using hUpper z)
  have h1 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.1.val) 500 512
    (A := 106459) (B := 100000) (U := 1031595121834008315) (S := 10^18) (u := 137496012517) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Threshold65Budget4Sample1000.numerator z.1.val z.2.val) (fun z => z.1.val)
      (k := 33) (D := Table1AliasInteger.table1Threshold65Budget4Sample1000.denominator) (U := 1031595121834008315) (S := 10^18)
      Table1AliasInteger.table1Threshold65Budget4Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.1.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_first_eq_kernel] using
          Table1AliasInteger.table1Threshold65Budget4Sample1000.firstMassCertificate))
    Table1AliasInteger.table1Threshold65Budget4Sample1000.firstPowerCertificate
  have h2 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.2.val) 500 512
    (A := 5333) (B := 5000) (U := 1032528958348617021) (S := 10^18) (u := 82288991521) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Threshold65Budget4Sample1000.numerator z.1.val z.2.val) (fun z => z.2.val)
      (k := 32) (D := Table1AliasInteger.table1Threshold65Budget4Sample1000.denominator) (U := 1032528958348617021) (S := 10^18)
      Table1AliasInteger.table1Threshold65Budget4Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.2.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_second_eq_kernel] using
          Table1AliasInteger.table1Threshold65Budget4Sample1000.secondMassCertificate))
    Table1AliasInteger.table1Threshold65Budget4Sample1000.secondPowerCertificate
  exact (add_le_add h1 h2).trans (by norm_num)

theorem table1Threshold65Budget4Sample1000_aliasBound (p : Table1BlockCounts 33 32 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Threshold65Budget4Sample1000AliasInput.aliasUpperMass 33 32 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (106459/100000) 500 512 +
      table1ChernoffBound p (fun z => z.2.val) (5333/5000) 500 512 ≤
        (21978501/10^14 : ℝ) :=
  (table1Threshold65Budget4Sample1000_aliasBoundPrecise p hp hUpper).trans (by norm_num)

end Paper
