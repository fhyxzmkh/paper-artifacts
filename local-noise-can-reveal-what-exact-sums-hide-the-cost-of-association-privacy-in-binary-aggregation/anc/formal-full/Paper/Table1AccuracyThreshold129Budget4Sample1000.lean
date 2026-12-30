import Paper.Table1AccuracyRowsCore
import Paper.Table1AliasThreshold129Rows
import Paper.Table1AliasWeightBridge
import Paper.Table1PackedMersenne
import Paper.Table1PackedThreshold129Budget4Sample1000

set_option autoImplicit false

namespace Paper

attribute [local irreducible] packedTable1Power packedBlockRow packedBlockRowFast packedBlockScoreNumerator originalTable1Accuracy packedTable1PowerMersenne

theorem table1Threshold129Budget4Sample1000_accuracy_rounding :
    let accuracy := originalTable1Accuracy
      (integerThresholdMask 129 (Real.exp ((4 : ℕ) : ℝ)) (Real.one_le_exp_iff.2 (Nat.cast_nonneg 4)) 74) ((1000 : ℕ)/2)
      (table1TypicalLeft 129) (table1TypicalRight 129)
    (503/1000 : ℝ) < accuracy ∧ accuracy < (53/100 : ℝ) := by
  dsimp only
  let d := table1Threshold129Budget4Sample1000Input
  obtain ⟨hL,hLo,hHi⟩ := d.exp_bounds_of_one_powers 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let weight := table1BlockWeight d.dimension 65 64
    (table1ThresholdDensity d.dimension (Real.exp ((4 : ℕ) : ℝ)) d.cutoffCount)
  have hp (z : Table1BlockCounts 65 64) : 0 ≤ weight z := by
    change 0 ≤ table1BlockWeight d.dimension 65 64
      (table1ThresholdDensity d.dimension (Real.exp ((4 : ℕ) : ℝ)) d.cutoffCount) z
    rw [table1ThresholdBlockWeight_eq (d := d) (by decide +kernel)]
    split <;> positivity
  have hUpper (z : Table1BlockCounts 65 64) :
      weight z ≤ table1Threshold129Budget4Sample1000AliasInput.aliasUpperMass 65 64 z.1.val z.2.val :=
    table1ThresholdBlockWeight_le_aliasUpperMass d (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hLo hHi z
  have hAlias := table1Threshold129Budget4Sample1000_aliasBoundPrecise weight hp hUpper
  let c : ℕ → ℕ → ℕ := fun x y => table1Threshold129Budget4Sample1000Input.lowerWord 46 65 64 x y
  have hRaw : table1ThresholdPackedObservation 1024 1025 96 65 64 (packedTable1PowerMersenne 1024 1025 46 50 1000) packedBlockRowFast c = (70368730289441,67624708213317) := by
    delta table1ThresholdPackedObservation
    dsimp only [c]
    simpa only [table1Threshold129Budget4Sample1000Packed] using table1Threshold129Budget4Sample1000_packedData
  have hCoeff : c = d.lowerWord 46 65 64 := rfl
  have hData := (congrArg (table1ThresholdPackedObservation 1024 1025 96 65 64 (packedTable1PowerMersenne 1024 1025 46 50 1000) packedBlockRowFast) hCoeff).symm.trans hRaw
  have h := table1TypicalThresholdAccuracy_observation d 4 (packedTable1PowerMersenne 1024 1025 46 50 1000) packedBlockRowFast
    (P := 1024) (Q := 1025) (p := 46) (l := 50) (w := 96) (n := 1000)
    (H := 512) (a := 65) (b := 64)
    (mass := 70368730289441) (dot := 67624708213317)
    (r₁ := 25753/25000) (r₂ := 51531/50000) (τ := 1694906655817748/10^18)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hLo hHi (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun c => packedBlockRowFast_eq_packedBlockRow (by decide +kernel) (by decide +kernel) (by decide +kernel) 96 c true)
    (packedTable1PowerMersenne_eq 1024 1025 46 50 1000) hData hAlias
  let lo : ℝ := ((67624708213317 : ℕ) : ℝ)/(2*(2 : ℝ)^46)
  let hi := lo+(1-((70368730289441 : ℕ) : ℝ)/(2 : ℝ)^46)
  have hLowerRound : (503/1000 : ℝ) < max lo (1-hi)-1694906655817748/10^18 := by
    norm_num [lo,hi,max_def]
  have hUpperRound : max hi (1-lo)+1694906655817748/10^18 < (53/100 : ℝ) := by
    norm_num [lo,hi,max_def]
  have hRound (a : ℝ) (hl : max lo (1-hi)-1694906655817748/10^18 ≤ a)
      (hh : a ≤ max hi (1-lo)+1694906655817748/10^18) :
      (503/1000 : ℝ) < a ∧ a < (53/100 : ℝ) :=
    ⟨hLowerRound.trans_le hl, hh.trans_lt hUpperRound⟩
  let accuracy := originalTable1Accuracy
    (integerThresholdMask d.dimension (Real.exp ((4 : ℕ) : ℝ)) (Real.one_le_exp_iff.2 (Nat.cast_nonneg 4)) d.cutoffCount)
    ((1000 : ℕ)/2) (table1TypicalLeft d.dimension) (table1TypicalRight d.dimension)
  change _ < accuracy ∧ accuracy < _
  exact hRound accuracy h.1 h.2

end Paper
