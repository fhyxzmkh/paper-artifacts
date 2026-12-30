import Paper.Table1AliasIntegerBridge
import Paper.Table1AliasHalf65Integer

set_option autoImplicit false

namespace Paper

def table1Half65Budget1Sample1000AliasInput : Table1ThresholdWeights :=
  ⟨65, 33, 55464002213405654539818183437977, 20404066139399312202792960000000, 7450664297334159593182242641834911, 2740946218059307605908520960000000⟩

theorem table1Half65Budget1Sample1000_aliasBoundPrecise (p : Table1BlockCounts 33 32 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Half65Budget1Sample1000AliasInput.aliasUpperMass 33 32 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (10667/10000) 500 512 +
      table1ChernoffBound p (fun z => z.2.val) (106863/100000) 500 512 ≤
        (126276620793/10^18 : ℝ) := by
  have hC : ∀ z, p z ≤ (Table1AliasInteger.table1Half65Budget1Sample1000.numerator z.1.val z.2.val : ℝ)/Table1AliasInteger.table1Half65Budget1Sample1000.denominator :=
    (fun z => by
      simpa only [Table1ThresholdWeights.aliasUpperMass_eq_kernel, table1Half65Budget1Sample1000AliasInput,
        Table1AliasInteger.table1Half65Budget1Sample1000.numerator, Table1AliasInteger.table1Half65Budget1Sample1000.denominator] using hUpper z)
  have h1 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.1.val) 500 512
    (A := 10667) (B := 10000) (U := 1032527637644200751) (S := 10^18) (u := 78382214013) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Half65Budget1Sample1000.numerator z.1.val z.2.val) (fun z => z.1.val)
      (k := 33) (D := Table1AliasInteger.table1Half65Budget1Sample1000.denominator) (U := 1032527637644200751) (S := 10^18)
      Table1AliasInteger.table1Half65Budget1Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.1.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_first_eq_kernel] using
          Table1AliasInteger.table1Half65Budget1Sample1000.firstMassCertificate))
    Table1AliasInteger.table1Half65Budget1Sample1000.firstPowerCertificate
  have h2 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.2.val) 500 512
    (A := 106863) (B := 100000) (U := 1033422060966510641) (S := 10^18) (u := 47894406780) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Half65Budget1Sample1000.numerator z.1.val z.2.val) (fun z => z.2.val)
      (k := 32) (D := Table1AliasInteger.table1Half65Budget1Sample1000.denominator) (U := 1033422060966510641) (S := 10^18)
      Table1AliasInteger.table1Half65Budget1Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.2.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_second_eq_kernel] using
          Table1AliasInteger.table1Half65Budget1Sample1000.secondMassCertificate))
    Table1AliasInteger.table1Half65Budget1Sample1000.secondPowerCertificate
  exact (add_le_add h1 h2).trans (by norm_num)

theorem table1Half65Budget1Sample1000_aliasBound (p : Table1BlockCounts 33 32 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Half65Budget1Sample1000AliasInput.aliasUpperMass 33 32 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (10667/10000) 500 512 +
      table1ChernoffBound p (fun z => z.2.val) (106863/100000) 500 512 ≤
        (12627663/10^14 : ℝ) :=
  (table1Half65Budget1Sample1000_aliasBoundPrecise p hp hUpper).trans (by norm_num)

def table1Half65Budget2Sample1000AliasInput : Table1ThresholdWeights :=
  ⟨65, 33, 3076255541528667345957543001248867654658571414193385863405852529, 416325915020981552512954122962462246012024625561600000000000000, 55512398471569926109957622365536381814823943646405413652976978377921, 7512786170293621440230707350690058990285211934759321600000000000000⟩

theorem table1Half65Budget2Sample1000_aliasBoundPrecise (p : Table1BlockCounts 33 32 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Half65Budget2Sample1000AliasInput.aliasUpperMass 33 32 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (26913/25000) 500 512 +
      table1ChernoffBound p (fun z => z.2.val) (21567/20000) 500 512 ≤
        (10497482024/10^18 : ℝ) := by
  have hC : ∀ z, p z ≤ (Table1AliasInteger.table1Half65Budget2Sample1000.numerator z.1.val z.2.val : ℝ)/Table1AliasInteger.table1Half65Budget2Sample1000.denominator :=
    (fun z => by
      simpa only [Table1ThresholdWeights.aliasUpperMass_eq_kernel, table1Half65Budget2Sample1000AliasInput,
        Table1AliasInteger.table1Half65Budget2Sample1000.numerator, Table1AliasInteger.table1Half65Budget2Sample1000.denominator] using hUpper z)
  have h1 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.1.val) 500 512
    (A := 26913) (B := 25000) (U := 1037071688393011506) (S := 10^18) (u := 6458067617) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Half65Budget2Sample1000.numerator z.1.val z.2.val) (fun z => z.1.val)
      (k := 33) (D := Table1AliasInteger.table1Half65Budget2Sample1000.denominator) (U := 1037071688393011506) (S := 10^18)
      Table1AliasInteger.table1Half65Budget2Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.1.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_first_eq_kernel] using
          Table1AliasInteger.table1Half65Budget2Sample1000.firstMassCertificate))
    Table1AliasInteger.table1Half65Budget2Sample1000.firstPowerCertificate
  have h2 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.2.val) 500 512
    (A := 21567) (B := 20000) (U := 1037902488720869062) (S := 10^18) (u := 4039414407) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Half65Budget2Sample1000.numerator z.1.val z.2.val) (fun z => z.2.val)
      (k := 32) (D := Table1AliasInteger.table1Half65Budget2Sample1000.denominator) (U := 1037902488720869062) (S := 10^18)
      Table1AliasInteger.table1Half65Budget2Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.2.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_second_eq_kernel] using
          Table1AliasInteger.table1Half65Budget2Sample1000.secondMassCertificate))
    Table1AliasInteger.table1Half65Budget2Sample1000.secondPowerCertificate
  exact (add_le_add h1 h2).trans (by norm_num)

theorem table1Half65Budget2Sample1000_aliasBound (p : Table1BlockCounts 33 32 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Half65Budget2Sample1000AliasInput.aliasUpperMass 33 32 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (26913/25000) 500 512 +
      table1ChernoffBound p (fun z => z.2.val) (21567/20000) 500 512 ≤
        (1049749/10^14 : ℝ) :=
  (table1Half65Budget2Sample1000_aliasBoundPrecise p hp hUpper).trans (by norm_num)

def table1Half65Budget4Sample1000AliasInput : Table1ThresholdWeights :=
  ⟨65, 33, 9463348156785834385974800379356990543542239245843355240624806504439191156046420025042033194583398335963239064307511329295695841, 173327267518057553096592574736593061920047030068596029989828240699569582081197686327096684115394560000000000000000000000000000, 3081626384066359068471313803129605917763489880988109532145542796086825631538991804570075309254414507924942927129122464305909148300282241, 56441956040555099090847693137326385126507435268444952930563915512617046167620792560491523520704518092226560000000000000000000000000000⟩

theorem table1Half65Budget4Sample1000_aliasBoundPrecise (p : Table1BlockCounts 33 32 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Half65Budget4Sample1000AliasInput.aliasUpperMass 33 32 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (1089/1000) 500 512 +
      table1ChernoffBound p (fun z => z.2.val) (109059/100000) 500 512 ≤
        (444635659/10^18 : ℝ) := by
  have hC : ∀ z, p z ≤ (Table1AliasInteger.table1Half65Budget4Sample1000.numerator z.1.val z.2.val : ℝ)/Table1AliasInteger.table1Half65Budget4Sample1000.denominator :=
    (fun z => by
      simpa only [Table1ThresholdWeights.aliasUpperMass_eq_kernel, table1Half65Budget4Sample1000AliasInput,
        Table1AliasInteger.table1Half65Budget4Sample1000.numerator, Table1AliasInteger.table1Half65Budget4Sample1000.denominator] using hUpper z)
  have h1 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.1.val) 500 512
    (A := 1089) (B := 1000) (U := 1042717931676672625) (S := 10^18) (u := 266794368) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Half65Budget4Sample1000.numerator z.1.val z.2.val) (fun z => z.1.val)
      (k := 33) (D := Table1AliasInteger.table1Half65Budget4Sample1000.denominator) (U := 1042717931676672625) (S := 10^18)
      Table1AliasInteger.table1Half65Budget4Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.1.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_first_eq_kernel] using
          Table1AliasInteger.table1Half65Budget4Sample1000.firstMassCertificate))
    Table1AliasInteger.table1Half65Budget4Sample1000.firstPowerCertificate
  have h2 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.2.val) 500 512
    (A := 109059) (B := 100000) (U := 1043430176689201396) (S := 10^18) (u := 177841291) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Half65Budget4Sample1000.numerator z.1.val z.2.val) (fun z => z.2.val)
      (k := 32) (D := Table1AliasInteger.table1Half65Budget4Sample1000.denominator) (U := 1043430176689201396) (S := 10^18)
      Table1AliasInteger.table1Half65Budget4Sample1000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.2.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_second_eq_kernel] using
          Table1AliasInteger.table1Half65Budget4Sample1000.secondMassCertificate))
    Table1AliasInteger.table1Half65Budget4Sample1000.secondPowerCertificate
  exact (add_le_add h1 h2).trans (by norm_num)

theorem table1Half65Budget4Sample1000_aliasBound (p : Table1BlockCounts 33 32 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Half65Budget4Sample1000AliasInput.aliasUpperMass 33 32 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (1089/1000) 500 512 +
      table1ChernoffBound p (fun z => z.2.val) (109059/100000) 500 512 ≤
        (44464/10^14 : ℝ) :=
  (table1Half65Budget4Sample1000_aliasBoundPrecise p hp hUpper).trans (by norm_num)

def table1Half65Budget4Sample100AliasInput : Table1ThresholdWeights :=
  ⟨65, 33, 9463348156785834385974800379356990543542239245843355240624806504439191156046420025042033194583398335963239064307511329295695841, 173327267518057553096592574736593061920047030068596029989828240699569582081197686327096684115394560000000000000000000000000000, 3081626384066359068471313803129605917763489880988109532145542796086825631538991804570075309254414507924942927129122464305909148300282241, 56441956040555099090847693137326385126507435268444952930563915512617046167620792560491523520704518092226560000000000000000000000000000⟩

theorem table1Half65Budget4Sample100_aliasBoundPrecise (p : Table1BlockCounts 33 32 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Half65Budget4Sample100AliasInput.aliasUpperMass 33 32 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (1067/800) 50 192 +
      table1ChernoffBound p (fun z => z.2.val) (133971/100000) 50 192 ≤
        (75941/10^18 : ℝ) := by
  have hC : ∀ z, p z ≤ (Table1AliasInteger.table1Half65Budget4Sample100.numerator z.1.val z.2.val : ℝ)/Table1AliasInteger.table1Half65Budget4Sample100.denominator :=
    (fun z => by
      simpa only [Table1ThresholdWeights.aliasUpperMass_eq_kernel, table1Half65Budget4Sample100AliasInput,
        Table1AliasInteger.table1Half65Budget4Sample100.numerator, Table1AliasInteger.table1Half65Budget4Sample100.denominator] using hUpper z)
  have h1 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.1.val) 50 192
    (A := 1067) (B := 800) (U := 1614098866721781925) (S := 10^18) (u := 48223) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Half65Budget4Sample100.numerator z.1.val z.2.val) (fun z => z.1.val)
      (k := 33) (D := Table1AliasInteger.table1Half65Budget4Sample100.denominator) (U := 1614098866721781925) (S := 10^18)
      Table1AliasInteger.table1Half65Budget4Sample100.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.1.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_first_eq_kernel] using
          Table1AliasInteger.table1Half65Budget4Sample100.firstMassCertificate))
    Table1AliasInteger.table1Half65Budget4Sample100.firstPowerCertificate
  have h2 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.2.val) 50 192
    (A := 133971) (B := 100000) (U := 1623887015456986586) (S := 10^18) (u := 27718) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Half65Budget4Sample100.numerator z.1.val z.2.val) (fun z => z.2.val)
      (k := 32) (D := Table1AliasInteger.table1Half65Budget4Sample100.denominator) (U := 1623887015456986586) (S := 10^18)
      Table1AliasInteger.table1Half65Budget4Sample100.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.2.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_second_eq_kernel] using
          Table1AliasInteger.table1Half65Budget4Sample100.secondMassCertificate))
    Table1AliasInteger.table1Half65Budget4Sample100.secondPowerCertificate
  exact (add_le_add h1 h2).trans (by norm_num)

theorem table1Half65Budget4Sample100_aliasBound (p : Table1BlockCounts 33 32 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Half65Budget4Sample100AliasInput.aliasUpperMass 33 32 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (1067/800) 50 192 +
      table1ChernoffBound p (fun z => z.2.val) (133971/100000) 50 192 ≤
        (8/10^14 : ℝ) :=
  (table1Half65Budget4Sample100_aliasBoundPrecise p hp hUpper).trans (by norm_num)

def table1Half65Budget4Sample10000AliasInput : Table1ThresholdWeights :=
  ⟨65, 33, 9463348156785834385974800379356990543542239245843355240624806504439191156046420025042033194583398335963239064307511329295695841, 173327267518057553096592574736593061920047030068596029989828240699569582081197686327096684115394560000000000000000000000000000, 3081626384066359068471313803129605917763489880988109532145542796086825631538991804570075309254414507924942927129122464305909148300282241, 56441956040555099090847693137326385126507435268444952930563915512617046167620792560491523520704518092226560000000000000000000000000000⟩

theorem table1Half65Budget4Sample10000_aliasBoundPrecise (p : Table1BlockCounts 33 32 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Half65Budget4Sample10000AliasInput.aliasUpperMass 33 32 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (10203/10000) 5000 1168 +
      table1ChernoffBound p (fun z => z.2.val) (102067/100000) 5000 1168 ≤
        (25683624675372/10^18 : ℝ) := by
  have hC : ∀ z, p z ≤ (Table1AliasInteger.table1Half65Budget4Sample10000.numerator z.1.val z.2.val : ℝ)/Table1AliasInteger.table1Half65Budget4Sample10000.denominator :=
    (fun z => by
      simpa only [Table1ThresholdWeights.aliasUpperMass_eq_kernel, table1Half65Budget4Sample10000AliasInput,
        Table1AliasInteger.table1Half65Budget4Sample10000.numerator, Table1AliasInteger.table1Half65Budget4Sample10000.denominator] using hUpper z)
  have h1 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.1.val) 5000 1168
    (A := 10203) (B := 10000) (U := 1002326163108321190) (S := 10^18) (u := 14196834969006) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Half65Budget4Sample10000.numerator z.1.val z.2.val) (fun z => z.1.val)
      (k := 33) (D := Table1AliasInteger.table1Half65Budget4Sample10000.denominator) (U := 1002326163108321190) (S := 10^18)
      Table1AliasInteger.table1Half65Budget4Sample10000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.1.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_first_eq_kernel] using
          Table1AliasInteger.table1Half65Budget4Sample10000.firstMassCertificate))
    Table1AliasInteger.table1Half65Budget4Sample10000.firstPowerCertificate
  have h2 := table1_chernoffBound_le_of_rational_product p
    (fun z => z.2.val) 5000 1168
    (A := 102067) (B := 100000) (U := 1002368595183194569) (S := 10^18) (u := 11486789706366) (d := 10^18)
    (by decide) (by decide) (by decide) (by decide) hp
    (table1_axisMoment_product_le_of_scaled_rows p
      (fun z => Table1AliasInteger.table1Half65Budget4Sample10000.numerator z.1.val z.2.val) (fun z => z.2.val)
      (k := 32) (D := Table1AliasInteger.table1Half65Budget4Sample10000.denominator) (U := 1002368595183194569) (S := 10^18)
      Table1AliasInteger.table1Half65Budget4Sample10000.denominator_pos (by decide) (by decide) (by decide)
      (fun z => Nat.le_of_lt_succ z.2.isLt) hp hC (by
        simpa only [table1AxisMomentNumerator_second_eq_kernel] using
          Table1AliasInteger.table1Half65Budget4Sample10000.secondMassCertificate))
    Table1AliasInteger.table1Half65Budget4Sample10000.secondPowerCertificate
  exact (add_le_add h1 h2).trans (by norm_num)

theorem table1Half65Budget4Sample10000_aliasBound (p : Table1BlockCounts 33 32 → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hUpper : ∀ z, p z ≤ table1Half65Budget4Sample10000AliasInput.aliasUpperMass 33 32 z.1.val z.2.val) :
    table1ChernoffBound p (fun z => z.1.val) (10203/10000) 5000 1168 +
      table1ChernoffBound p (fun z => z.2.val) (102067/100000) 5000 1168 ≤
        (2568362468/10^14 : ℝ) :=
  (table1Half65Budget4Sample10000_aliasBoundPrecise p hp hUpper).trans (by norm_num)

end Paper
