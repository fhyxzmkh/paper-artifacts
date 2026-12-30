import Paper.Table1AccuracyRowsCore
import Paper.Table1AliasThreshold129Rows
import Paper.Table1AliasWeightBridge
import Paper.Table1PackedMersenne
import Paper.Table1PackedThreshold129Budget1Sample1000

set_option autoImplicit false

namespace Paper

attribute [local irreducible] packedTable1Power packedBlockRow packedBlockRowFast packedBlockScoreNumerator originalTable1Accuracy packedTable1PowerMersenne

theorem table1Threshold129Budget1Sample1000_accuracy_rounding :
    let accuracy := originalTable1Accuracy
      (integerThresholdMask 129 (Real.exp ((1 : ℕ) : ℝ)) (Real.one_le_exp_iff.2 (Nat.cast_nonneg 1)) 67) ((1000 : ℕ)/2)
      (table1TypicalLeft 129) (table1TypicalRight 129)
    (10053/20000 : ℝ) < accuracy ∧ accuracy < (2011/4000 : ℝ) := by
  dsimp only
  let d := table1Threshold129Budget1Sample1000Input
  obtain ⟨hL,hLo,hHi⟩ := d.exp_bounds_of_one_powers 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let weight := table1BlockWeight d.dimension 65 64
    (table1ThresholdDensity d.dimension (Real.exp ((1 : ℕ) : ℝ)) d.cutoffCount)
  have hp (z : Table1BlockCounts 65 64) : 0 ≤ weight z := by
    change 0 ≤ table1BlockWeight d.dimension 65 64
      (table1ThresholdDensity d.dimension (Real.exp ((1 : ℕ) : ℝ)) d.cutoffCount) z
    rw [table1ThresholdBlockWeight_eq (d := d) (by decide +kernel)]
    split <;> positivity
  have hUpper (z : Table1BlockCounts 65 64) :
      weight z ≤ table1Threshold129Budget1Sample1000AliasInput.aliasUpperMass 65 64 z.1.val z.2.val :=
    table1ThresholdBlockWeight_le_aliasUpperMass d (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hLo hHi z
  have hAlias := table1Threshold129Budget1Sample1000_aliasBoundPrecise weight hp hUpper
  let c : ℕ → ℕ → ℕ := fun x y => table1Threshold129Budget1Sample1000Input.lowerWord 55 65 64 x y
  have hRaw : table1ThresholdPackedObservation 1536 1537 112 65 64 (packedTable1PowerMersenne 1536 1537 55 57 1000) packedBlockRowFast c = (36028797002062571,36226638332363787) := by
    delta table1ThresholdPackedObservation
    dsimp only [c]
    simpa only [table1Threshold129Budget1Sample1000Packed] using table1Threshold129Budget1Sample1000_packedData
  have hCoeff : c = d.lowerWord 55 65 64 := rfl
  have hData := (congrArg (table1ThresholdPackedObservation 1536 1537 112 65 64 (packedTable1PowerMersenne 1536 1537 55 57 1000) packedBlockRowFast) hCoeff).symm.trans hRaw
  have h := table1TypicalThresholdAccuracy_observation d 1 (packedTable1PowerMersenne 1536 1537 55 57 1000) packedBlockRowFast
    (P := 1536) (Q := 1537) (p := 55) (l := 57) (w := 112) (n := 1000)
    (H := 768) (a := 65) (b := 64)
    (mass := 36028797002062571) (dot := 36226638332363787)
    (r₁ := 26193/25000) (r₂ := 52423/50000) (τ := 38979150854/10^18)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hLo hHi (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun c => packedBlockRowFast_eq_packedBlockRow (by decide +kernel) (by decide +kernel) (by decide +kernel) 112 c true)
    (packedTable1PowerMersenne_eq 1536 1537 55 57 1000) hData hAlias
  let lo : ℝ := ((36226638332363787 : ℕ) : ℝ)/(2*(2 : ℝ)^55)
  let hi := lo+(1-((36028797002062571 : ℕ) : ℝ)/(2 : ℝ)^55)
  have hLowerRound : (10053/20000 : ℝ) < max lo (1-hi)-38979150854/10^18 := by
    norm_num [lo,hi,max_def]
  have hUpperRound : max hi (1-lo)+38979150854/10^18 < (2011/4000 : ℝ) := by
    norm_num [lo,hi,max_def]
  have hRound (a : ℝ) (hl : max lo (1-hi)-38979150854/10^18 ≤ a)
      (hh : a ≤ max hi (1-lo)+38979150854/10^18) :
      (10053/20000 : ℝ) < a ∧ a < (2011/4000 : ℝ) :=
    ⟨hLowerRound.trans_le hl, hh.trans_lt hUpperRound⟩
  let accuracy := originalTable1Accuracy
    (integerThresholdMask d.dimension (Real.exp ((1 : ℕ) : ℝ)) (Real.one_le_exp_iff.2 (Nat.cast_nonneg 1)) d.cutoffCount)
    ((1000 : ℕ)/2) (table1TypicalLeft d.dimension) (table1TypicalRight d.dimension)
  change _ < accuracy ∧ accuracy < _
  exact hRound accuracy h.1 h.2

theorem table1Threshold129Budget1_below_exact_display_lower :
    let accuracy := originalTable1Accuracy
      (integerThresholdMask 129 (Real.exp ((1 : ℕ) : ℝ)) (Real.one_le_exp_iff.2 (Nat.cast_nonneg 1)) 67) ((1000 : ℕ)/2)
      (table1TypicalLeft 129) (table1TypicalRight 129)
    accuracy < (503/1000 : ℝ) := by
  dsimp only
  have h := table1Threshold129Budget1Sample1000_accuracy_rounding
  have hUpper : (2011/4000 : ℝ) < 503/1000 := by norm_num
  exact h.2.trans hUpper

theorem table1Threshold129Budget1_accuracy_rounding_milli :
    let accuracy := originalTable1Accuracy
      (integerThresholdMask 129 (Real.exp ((1 : ℕ) : ℝ)) (Real.one_le_exp_iff.2 (Nat.cast_nonneg 1)) 67) ((1000 : ℕ)/2)
      (table1TypicalLeft 129) (table1TypicalRight 129)
    (201/400 : ℝ) < accuracy ∧ accuracy < (1007/2000 : ℝ) := by
  dsimp only
  have h := table1Threshold129Budget1Sample1000_accuracy_rounding
  have hLower : (201/400 : ℝ) < 10053/20000 := by norm_num
  have hUpper : (2011/4000 : ℝ) < 1007/2000 := by norm_num
  exact ⟨hLower.trans h.1,h.2.trans hUpper⟩

end Paper
