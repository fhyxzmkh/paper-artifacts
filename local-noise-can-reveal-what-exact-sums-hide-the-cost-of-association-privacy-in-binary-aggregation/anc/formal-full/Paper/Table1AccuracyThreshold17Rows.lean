import Paper.Table1AccuracyRowsCore
import Paper.Table1AliasThreshold17First
import Paper.Table1AliasThreshold17Rows
import Paper.Table1AliasWeightBridge
import Paper.Table1PackedThreshold17Budget2Sample1000
import Paper.Table1PackedThreshold17Budget4Sample1000
import Paper.Table1Threshold17FirstData

set_option autoImplicit false

namespace Paper

theorem table1Threshold17Budget1Sample1000_accuracy_rounding :
    let accuracy := originalTable1Accuracy
      (integerThresholdMask 17 (Real.exp ((1 : ℕ) : ℝ)) (Real.one_le_exp_iff.2 (Nat.cast_nonneg 1)) 10) ((1000 : ℕ)/2)
      (table1TypicalLeft 17) (table1TypicalRight 17)
    (10143/20000 : ℝ) < accuracy ∧ accuracy < (2029/4000 : ℝ) := by
  dsimp only
  let d := table1Threshold17Budget1Input
  obtain ⟨hL,hLo,hHi⟩ := d.exp_bounds_of_one_powers 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let weight := table1BlockWeight d.dimension 9 8
    (table1ThresholdDensity d.dimension (Real.exp ((1 : ℕ) : ℝ)) d.cutoffCount)
  have hp (z : Table1BlockCounts 9 8) : 0 ≤ weight z := by
    change 0 ≤ table1BlockWeight d.dimension 9 8
      (table1ThresholdDensity d.dimension (Real.exp ((1 : ℕ) : ℝ)) d.cutoffCount) z
    rw [table1ThresholdBlockWeight_eq (d := d) (by decide +kernel)]
    split <;> positivity
  have hUpper (z : Table1BlockCounts 9 8) :
      weight z ≤ table1Threshold17Budget1Input.aliasUpperMass 9 8 z.1.val z.2.val :=
    table1ThresholdBlockWeight_le_aliasUpperMass d (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hLo hHi z
  have hAlias := table1Threshold17Budget1_aliasBoundPrecise weight hp hUpper
  have h := table1TypicalThresholdAccuracy_packed d 1 table1Threshold17Budget1Packed packedBlockRow
    (P := 512) (Q := 513) (p := 55) (l := 57) (w := 112) (n := 1000)
    (H := 256) (a := 9) (b := 8)
    (mass := 36028797017075310) (dot := 35510698075472356)
    (r₁ := 55621/50000) (r₂ := 112681/100000) (τ := 1352336983660/10^18)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hLo hHi (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ => rfl)
    (by unfold table1Threshold17Budget1Packed; rfl) table1Threshold17Budget1_packedData hAlias
  let lo : ℝ := ((35510698075472356 : ℕ) : ℝ)/(2*(2 : ℝ)^55)
  let hi := lo+(1-((36028797017075310 : ℕ) : ℝ)/(2 : ℝ)^55)
  have hLowerRound : (10143/20000 : ℝ) < max lo (1-hi)-1352336983660/10^18 := by
    norm_num [lo,hi,max_def]
  have hUpperRound : max hi (1-lo)+1352336983660/10^18 < (2029/4000 : ℝ) := by
    norm_num [lo,hi,max_def]
  have hRound (a : ℝ) (hl : max lo (1-hi)-1352336983660/10^18 ≤ a)
      (hh : a ≤ max hi (1-lo)+1352336983660/10^18) :
      (10143/20000 : ℝ) < a ∧ a < (2029/4000 : ℝ) :=
    ⟨hLowerRound.trans_le hl, hh.trans_lt hUpperRound⟩
  let accuracy := originalTable1Accuracy
    (integerThresholdMask d.dimension (Real.exp ((1 : ℕ) : ℝ)) (Real.one_le_exp_iff.2 (Nat.cast_nonneg 1)) d.cutoffCount)
    ((1000 : ℕ)/2) (table1TypicalLeft d.dimension) (table1TypicalRight d.dimension)
  change _ < accuracy ∧ accuracy < _
  exact hRound accuracy h.1 h.2

theorem table1Threshold17Budget2Sample1000_accuracy_rounding :
    let accuracy := originalTable1Accuracy
      (integerThresholdMask 17 (Real.exp ((2 : ℕ) : ℝ)) (Real.one_le_exp_iff.2 (Nat.cast_nonneg 2)) 11) ((1000 : ℕ)/2)
      (table1TypicalLeft 17) (table1TypicalRight 17)
    (10591/20000 : ℝ) < accuracy ∧ accuracy < (10593/20000 : ℝ) := by
  dsimp only
  let d := table1Threshold17Budget2Sample1000Input
  obtain ⟨hL,hLo,hHi⟩ := d.exp_bounds_of_one_powers 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let weight := table1BlockWeight d.dimension 9 8
    (table1ThresholdDensity d.dimension (Real.exp ((2 : ℕ) : ℝ)) d.cutoffCount)
  have hp (z : Table1BlockCounts 9 8) : 0 ≤ weight z := by
    change 0 ≤ table1BlockWeight d.dimension 9 8
      (table1ThresholdDensity d.dimension (Real.exp ((2 : ℕ) : ℝ)) d.cutoffCount) z
    rw [table1ThresholdBlockWeight_eq (d := d) (by decide +kernel)]
    split <;> positivity
  have hUpper (z : Table1BlockCounts 9 8) :
      weight z ≤ table1Threshold17Budget2Sample1000AliasInput.aliasUpperMass 9 8 z.1.val z.2.val :=
    table1ThresholdBlockWeight_le_aliasUpperMass d (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hLo hHi z
  have hAlias := table1Threshold17Budget2Sample1000_aliasBoundPrecise weight hp hUpper
  have h := table1TypicalThresholdAccuracy_packed d 2 table1Threshold17Budget2Sample1000Packed packedBlockRowFast
    (P := 512) (Q := 513) (p := 55) (l := 57) (w := 112) (n := 1000)
    (H := 256) (a := 9) (b := 8)
    (mass := 36028797017018682) (dot := 33898063719501998)
    (r₁ := 55387/50000) (r₂ := 56127/50000) (τ := 2439738325872/10^18)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hLo hHi (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun c => packedBlockRowFast_eq_packedBlockRow (by decide +kernel) (by decide +kernel) (by decide +kernel) 112 c true)
    (by unfold table1Threshold17Budget2Sample1000Packed; rfl) table1Threshold17Budget2Sample1000_packedData hAlias
  let lo : ℝ := ((33898063719501998 : ℕ) : ℝ)/(2*(2 : ℝ)^55)
  let hi := lo+(1-((36028797017018682 : ℕ) : ℝ)/(2 : ℝ)^55)
  have hLowerRound : (10591/20000 : ℝ) < max lo (1-hi)-2439738325872/10^18 := by
    norm_num [lo,hi,max_def]
  have hUpperRound : max hi (1-lo)+2439738325872/10^18 < (10593/20000 : ℝ) := by
    norm_num [lo,hi,max_def]
  have hRound (a : ℝ) (hl : max lo (1-hi)-2439738325872/10^18 ≤ a)
      (hh : a ≤ max hi (1-lo)+2439738325872/10^18) :
      (10591/20000 : ℝ) < a ∧ a < (10593/20000 : ℝ) :=
    ⟨hLowerRound.trans_le hl, hh.trans_lt hUpperRound⟩
  let accuracy := originalTable1Accuracy
    (integerThresholdMask d.dimension (Real.exp ((2 : ℕ) : ℝ)) (Real.one_le_exp_iff.2 (Nat.cast_nonneg 2)) d.cutoffCount)
    ((1000 : ℕ)/2) (table1TypicalLeft d.dimension) (table1TypicalRight d.dimension)
  change _ < accuracy ∧ accuracy < _
  exact hRound accuracy h.1 h.2

theorem table1Threshold17Budget4Sample1000_accuracy_rounding :
    let accuracy := originalTable1Accuracy
      (integerThresholdMask 17 (Real.exp ((4 : ℕ) : ℝ)) (Real.one_le_exp_iff.2 (Nat.cast_nonneg 4)) 12) ((1000 : ℕ)/2)
      (table1TypicalLeft 17) (table1TypicalRight 17)
    (10139/20000 : ℝ) < accuracy ∧ accuracy < (10141/20000 : ℝ) := by
  dsimp only
  let d := table1Threshold17Budget4Sample1000Input
  obtain ⟨hL,hLo,hHi⟩ := d.exp_bounds_of_one_powers 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let weight := table1BlockWeight d.dimension 9 8
    (table1ThresholdDensity d.dimension (Real.exp ((4 : ℕ) : ℝ)) d.cutoffCount)
  have hp (z : Table1BlockCounts 9 8) : 0 ≤ weight z := by
    change 0 ≤ table1BlockWeight d.dimension 9 8
      (table1ThresholdDensity d.dimension (Real.exp ((4 : ℕ) : ℝ)) d.cutoffCount) z
    rw [table1ThresholdBlockWeight_eq (d := d) (by decide +kernel)]
    split <;> positivity
  have hUpper (z : Table1BlockCounts 9 8) :
      weight z ≤ table1Threshold17Budget4Sample1000AliasInput.aliasUpperMass 9 8 z.1.val z.2.val :=
    table1ThresholdBlockWeight_le_aliasUpperMass d (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hLo hHi z
  have hAlias := table1Threshold17Budget4Sample1000_aliasBoundPrecise weight hp hUpper
  have h := table1TypicalThresholdAccuracy_packed d 4 table1Threshold17Budget4Sample1000Packed packedBlockRowFast
    (P := 512) (Q := 513) (p := 55) (l := 57) (w := 112) (n := 1000)
    (H := 256) (a := 9) (b := 8)
    (mass := 36028797017147539) (dot := 35520874432413087)
    (r₁ := 11289/10000) (r₂ := 114539/100000) (τ := 167888579789/10^18)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hLo hHi (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun c => packedBlockRowFast_eq_packedBlockRow (by decide +kernel) (by decide +kernel) (by decide +kernel) 112 c true)
    (by unfold table1Threshold17Budget4Sample1000Packed; rfl) table1Threshold17Budget4Sample1000_packedData hAlias
  let lo : ℝ := ((35520874432413087 : ℕ) : ℝ)/(2*(2 : ℝ)^55)
  let hi := lo+(1-((36028797017147539 : ℕ) : ℝ)/(2 : ℝ)^55)
  have hLowerRound : (10139/20000 : ℝ) < max lo (1-hi)-167888579789/10^18 := by
    norm_num [lo,hi,max_def]
  have hUpperRound : max hi (1-lo)+167888579789/10^18 < (10141/20000 : ℝ) := by
    norm_num [lo,hi,max_def]
  have hRound (a : ℝ) (hl : max lo (1-hi)-167888579789/10^18 ≤ a)
      (hh : a ≤ max hi (1-lo)+167888579789/10^18) :
      (10139/20000 : ℝ) < a ∧ a < (10141/20000 : ℝ) :=
    ⟨hLowerRound.trans_le hl, hh.trans_lt hUpperRound⟩
  let accuracy := originalTable1Accuracy
    (integerThresholdMask d.dimension (Real.exp ((4 : ℕ) : ℝ)) (Real.one_le_exp_iff.2 (Nat.cast_nonneg 4)) d.cutoffCount)
    ((1000 : ℕ)/2) (table1TypicalLeft d.dimension) (table1TypicalRight d.dimension)
  change _ < accuracy ∧ accuracy < _
  exact hRound accuracy h.1 h.2

end Paper
