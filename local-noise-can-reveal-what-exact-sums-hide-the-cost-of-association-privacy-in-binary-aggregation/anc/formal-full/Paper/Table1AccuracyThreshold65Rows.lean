import Paper.Table1AccuracyRowsCore
import Paper.Table1AliasThreshold65Rows
import Paper.Table1AliasWeightBridge
import Paper.Table1PackedMersenne
import Paper.Table1PackedThreshold65Budget1Sample1000
import Paper.Table1PackedThreshold65Budget2Sample1000
import Paper.Table1PackedThreshold65Budget4Sample1000

set_option autoImplicit false

namespace Paper

attribute [local irreducible] packedTable1Power packedBlockRow packedBlockRowFast packedBlockScoreNumerator originalTable1Accuracy packedTable1PowerMersenne

theorem table1Threshold65Budget1Sample1000_accuracy_rounding :
    let accuracy := originalTable1Accuracy
      (integerThresholdMask 65 (Real.exp ((1 : ℕ) : ℝ)) (Real.one_le_exp_iff.2 (Nat.cast_nonneg 1)) 35) ((1000 : ℕ)/2)
      (table1TypicalLeft 65) (table1TypicalRight 65)
    (10131/20000 : ℝ) < accuracy ∧ accuracy < (10133/20000 : ℝ) := by
  dsimp only
  let d := table1Threshold65Budget1Sample1000Input
  obtain ⟨hL,hLo,hHi⟩ := d.exp_bounds_of_one_powers 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let weight := table1BlockWeight d.dimension 33 32
    (table1ThresholdDensity d.dimension (Real.exp ((1 : ℕ) : ℝ)) d.cutoffCount)
  have hp (z : Table1BlockCounts 33 32) : 0 ≤ weight z := by
    change 0 ≤ table1BlockWeight d.dimension 33 32
      (table1ThresholdDensity d.dimension (Real.exp ((1 : ℕ) : ℝ)) d.cutoffCount) z
    rw [table1ThresholdBlockWeight_eq (d := d) (by decide +kernel)]
    split <;> positivity
  have hUpper (z : Table1BlockCounts 33 32) :
      weight z ≤ table1Threshold65Budget1Sample1000AliasInput.aliasUpperMass 33 32 z.1.val z.2.val :=
    table1ThresholdBlockWeight_le_aliasUpperMass d (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hLo hHi z
  have hAlias := table1Threshold65Budget1Sample1000_aliasBoundPrecise weight hp hUpper
  let c : ℕ → ℕ → ℕ := fun x y => table1Threshold65Budget1Sample1000Input.lowerWord 55 33 32 x y
  have hRaw : table1ThresholdPackedObservation 1024 1025 112 33 32 (packedTable1PowerMersenne 1024 1025 55 57 1000) packedBlockRowFast c = (36028797010541555,35550678334297519) := by
    delta table1ThresholdPackedObservation
    dsimp only [c]
    simpa only [table1Threshold65Budget1Sample1000Packed] using table1Threshold65Budget1Sample1000_packedData
  have hCoeff : c = d.lowerWord 55 33 32 := rfl
  have hData := (congrArg (table1ThresholdPackedObservation 1024 1025 112 33 32 (packedTable1PowerMersenne 1024 1025 55 57 1000) packedBlockRowFast) hCoeff).symm.trans hRaw
  have h := table1TypicalThresholdAccuracy_observation d 1 (packedTable1PowerMersenne 1024 1025 55 57 1000) packedBlockRowFast
    (P := 1024) (Q := 1025) (p := 55) (l := 57) (w := 112) (n := 1000)
    (H := 512) (a := 33) (b := 32)
    (mass := 36028797010541555) (dot := 35550678334297519)
    (r₁ := 106093/100000) (r₂ := 6643/6250) (τ := 546880487640/10^18)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hLo hHi (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun c => packedBlockRowFast_eq_packedBlockRow (by decide +kernel) (by decide +kernel) (by decide +kernel) 112 c true)
    (packedTable1PowerMersenne_eq 1024 1025 55 57 1000) hData hAlias
  let lo : ℝ := ((35550678334297519 : ℕ) : ℝ)/(2*(2 : ℝ)^55)
  let hi := lo+(1-((36028797010541555 : ℕ) : ℝ)/(2 : ℝ)^55)
  have hLowerRound : (10131/20000 : ℝ) < max lo (1-hi)-546880487640/10^18 := by
    norm_num [lo,hi,max_def]
  have hUpperRound : max hi (1-lo)+546880487640/10^18 < (10133/20000 : ℝ) := by
    norm_num [lo,hi,max_def]
  have hRound (a : ℝ) (hl : max lo (1-hi)-546880487640/10^18 ≤ a)
      (hh : a ≤ max hi (1-lo)+546880487640/10^18) :
      (10131/20000 : ℝ) < a ∧ a < (10133/20000 : ℝ) :=
    ⟨hLowerRound.trans_le hl, hh.trans_lt hUpperRound⟩
  let accuracy := originalTable1Accuracy
    (integerThresholdMask d.dimension (Real.exp ((1 : ℕ) : ℝ)) (Real.one_le_exp_iff.2 (Nat.cast_nonneg 1)) d.cutoffCount)
    ((1000 : ℕ)/2) (table1TypicalLeft d.dimension) (table1TypicalRight d.dimension)
  change _ < accuracy ∧ accuracy < _
  exact hRound accuracy h.1 h.2

theorem table1Threshold65Budget2Sample1000_accuracy_rounding :
    let accuracy := originalTable1Accuracy
      (integerThresholdMask 65 (Real.exp ((2 : ℕ) : ℝ)) (Real.one_le_exp_iff.2 (Nat.cast_nonneg 2)) 36) ((1000 : ℕ)/2)
      (table1TypicalLeft 65) (table1TypicalRight 65)
    (10083/20000 : ℝ) < accuracy ∧ accuracy < (2017/4000 : ℝ) := by
  dsimp only
  let d := table1Threshold65Budget2Sample1000Input
  obtain ⟨hL,hLo,hHi⟩ := d.exp_bounds_of_one_powers 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let weight := table1BlockWeight d.dimension 33 32
    (table1ThresholdDensity d.dimension (Real.exp ((2 : ℕ) : ℝ)) d.cutoffCount)
  have hp (z : Table1BlockCounts 33 32) : 0 ≤ weight z := by
    change 0 ≤ table1BlockWeight d.dimension 33 32
      (table1ThresholdDensity d.dimension (Real.exp ((2 : ℕ) : ℝ)) d.cutoffCount) z
    rw [table1ThresholdBlockWeight_eq (d := d) (by decide +kernel)]
    split <;> positivity
  have hUpper (z : Table1BlockCounts 33 32) :
      weight z ≤ table1Threshold65Budget2Sample1000AliasInput.aliasUpperMass 33 32 z.1.val z.2.val :=
    table1ThresholdBlockWeight_le_aliasUpperMass d (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hLo hHi z
  have hAlias := table1Threshold65Budget2Sample1000_aliasBoundPrecise weight hp hUpper
  let c : ℕ → ℕ → ℕ := fun x y => table1Threshold65Budget2Sample1000Input.lowerWord 55 33 32 x y
  have hRaw : table1ThresholdPackedObservation 1024 1025 112 33 32 (packedTable1PowerMersenne 1024 1025 55 57 1000) packedBlockRowFast c = (36028797010685952,36329726061347762) := by
    delta table1ThresholdPackedObservation
    dsimp only [c]
    simpa only [table1Threshold65Budget2Sample1000Packed] using table1Threshold65Budget2Sample1000_packedData
  have hCoeff : c = d.lowerWord 55 33 32 := rfl
  have hData := (congrArg (table1ThresholdPackedObservation 1024 1025 112 33 32 (packedTable1PowerMersenne 1024 1025 55 57 1000) packedBlockRowFast) hCoeff).symm.trans hRaw
  have h := table1TypicalThresholdAccuracy_observation d 2 (packedTable1PowerMersenne 1024 1025 55 57 1000) packedBlockRowFast
    (P := 1024) (Q := 1025) (p := 55) (l := 57) (w := 112) (n := 1000)
    (H := 512) (a := 33) (b := 32)
    (mass := 36028797010685952) (dot := 36329726061347762)
    (r₁ := 106347/100000) (r₂ := 53271/50000) (τ := 288299561396/10^18)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hLo hHi (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun c => packedBlockRowFast_eq_packedBlockRow (by decide +kernel) (by decide +kernel) (by decide +kernel) 112 c true)
    (packedTable1PowerMersenne_eq 1024 1025 55 57 1000) hData hAlias
  let lo : ℝ := ((36329726061347762 : ℕ) : ℝ)/(2*(2 : ℝ)^55)
  let hi := lo+(1-((36028797010685952 : ℕ) : ℝ)/(2 : ℝ)^55)
  have hLowerRound : (10083/20000 : ℝ) < max lo (1-hi)-288299561396/10^18 := by
    norm_num [lo,hi,max_def]
  have hUpperRound : max hi (1-lo)+288299561396/10^18 < (2017/4000 : ℝ) := by
    norm_num [lo,hi,max_def]
  have hRound (a : ℝ) (hl : max lo (1-hi)-288299561396/10^18 ≤ a)
      (hh : a ≤ max hi (1-lo)+288299561396/10^18) :
      (10083/20000 : ℝ) < a ∧ a < (2017/4000 : ℝ) :=
    ⟨hLowerRound.trans_le hl, hh.trans_lt hUpperRound⟩
  let accuracy := originalTable1Accuracy
    (integerThresholdMask d.dimension (Real.exp ((2 : ℕ) : ℝ)) (Real.one_le_exp_iff.2 (Nat.cast_nonneg 2)) d.cutoffCount)
    ((1000 : ℕ)/2) (table1TypicalLeft d.dimension) (table1TypicalRight d.dimension)
  change _ < accuracy ∧ accuracy < _
  exact hRound accuracy h.1 h.2

theorem table1Threshold65Budget4Sample1000_accuracy_rounding :
    let accuracy := originalTable1Accuracy
      (integerThresholdMask 65 (Real.exp ((4 : ℕ) : ℝ)) (Real.one_le_exp_iff.2 (Nat.cast_nonneg 4)) 39) ((1000 : ℕ)/2)
      (table1TypicalLeft 65) (table1TypicalRight 65)
    (401/800 : ℝ) < accuracy ∧ accuracy < (10027/20000 : ℝ) := by
  dsimp only
  let d := table1Threshold65Budget4Sample1000Input
  obtain ⟨hL,hLo,hHi⟩ := d.exp_bounds_of_one_powers 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let weight := table1BlockWeight d.dimension 33 32
    (table1ThresholdDensity d.dimension (Real.exp ((4 : ℕ) : ℝ)) d.cutoffCount)
  have hp (z : Table1BlockCounts 33 32) : 0 ≤ weight z := by
    change 0 ≤ table1BlockWeight d.dimension 33 32
      (table1ThresholdDensity d.dimension (Real.exp ((4 : ℕ) : ℝ)) d.cutoffCount) z
    rw [table1ThresholdBlockWeight_eq (d := d) (by decide +kernel)]
    split <;> positivity
  have hUpper (z : Table1BlockCounts 33 32) :
      weight z ≤ table1Threshold65Budget4Sample1000AliasInput.aliasUpperMass 33 32 z.1.val z.2.val :=
    table1ThresholdBlockWeight_le_aliasUpperMass d (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hLo hHi z
  have hAlias := table1Threshold65Budget4Sample1000_aliasBoundPrecise weight hp hUpper
  let c : ℕ → ℕ → ℕ := fun x y => table1Threshold65Budget4Sample1000Input.lowerWord 55 33 32 x y
  have hRaw : table1ThresholdPackedObservation 1024 1025 112 33 32 (packedTable1PowerMersenne 1024 1025 55 57 1000) packedBlockRowFast c = (36028797010525057,36124576078922265) := by
    delta table1ThresholdPackedObservation
    dsimp only [c]
    simpa only [table1Threshold65Budget4Sample1000Packed] using table1Threshold65Budget4Sample1000_packedData
  have hCoeff : c = d.lowerWord 55 33 32 := rfl
  have hData := (congrArg (table1ThresholdPackedObservation 1024 1025 112 33 32 (packedTable1PowerMersenne 1024 1025 55 57 1000) packedBlockRowFast) hCoeff).symm.trans hRaw
  have h := table1TypicalThresholdAccuracy_observation d 4 (packedTable1PowerMersenne 1024 1025 55 57 1000) packedBlockRowFast
    (P := 1024) (Q := 1025) (p := 55) (l := 57) (w := 112) (n := 1000)
    (H := 512) (a := 33) (b := 32)
    (mass := 36028797010525057) (dot := 36124576078922265)
    (r₁ := 106459/100000) (r₂ := 5333/5000) (τ := 219785004038/10^18)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hLo hHi (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun c => packedBlockRowFast_eq_packedBlockRow (by decide +kernel) (by decide +kernel) (by decide +kernel) 112 c true)
    (packedTable1PowerMersenne_eq 1024 1025 55 57 1000) hData hAlias
  let lo : ℝ := ((36124576078922265 : ℕ) : ℝ)/(2*(2 : ℝ)^55)
  let hi := lo+(1-((36028797010525057 : ℕ) : ℝ)/(2 : ℝ)^55)
  have hLowerRound : (401/800 : ℝ) < max lo (1-hi)-219785004038/10^18 := by
    norm_num [lo,hi,max_def]
  have hUpperRound : max hi (1-lo)+219785004038/10^18 < (10027/20000 : ℝ) := by
    norm_num [lo,hi,max_def]
  have hRound (a : ℝ) (hl : max lo (1-hi)-219785004038/10^18 ≤ a)
      (hh : a ≤ max hi (1-lo)+219785004038/10^18) :
      (401/800 : ℝ) < a ∧ a < (10027/20000 : ℝ) :=
    ⟨hLowerRound.trans_le hl, hh.trans_lt hUpperRound⟩
  let accuracy := originalTable1Accuracy
    (integerThresholdMask d.dimension (Real.exp ((4 : ℕ) : ℝ)) (Real.one_le_exp_iff.2 (Nat.cast_nonneg 4)) d.cutoffCount)
    ((1000 : ℕ)/2) (table1TypicalLeft d.dimension) (table1TypicalRight d.dimension)
  change _ < accuracy ∧ accuracy < _
  exact hRound accuracy h.1 h.2

end Paper
