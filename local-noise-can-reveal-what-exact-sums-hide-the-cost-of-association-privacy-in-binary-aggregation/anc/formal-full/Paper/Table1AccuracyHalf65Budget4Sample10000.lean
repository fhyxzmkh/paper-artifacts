import Paper.Table1AccuracyRowsCore
import Paper.Table1AliasHalf65Rows
import Paper.Table1AliasWeightBridge
import Paper.Table1HalfCubeThreshold
import Paper.Table1PackedHalf65Budget4Sample10000Verified
import Paper.Table1PackedMersenne

set_option autoImplicit false

namespace Paper

attribute [local irreducible] packedTable1Power packedBlockRow packedBlockRowFast packedBlockScoreNumerator originalTable1Accuracy packedTable1PowerMersenne

theorem table1Half65Budget4Sample10000_accuracy_rounding :
    let accuracy := originalTable1Accuracy
      (halfCubeMask (ε := ((4 : ℕ) : ℝ)) (Nat.cast_nonneg 4) (show Odd 65 by decide)) ((10000 : ℕ)/2)
      (table1TypicalLeft 65) (table1TypicalRight 65)
    (12791/20000 : ℝ) < accuracy ∧ accuracy < (12793/20000 : ℝ) := by
  dsimp only
  let d := table1Half65Budget4Sample10000Input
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
      weight z ≤ table1Half65Budget4Sample10000AliasInput.aliasUpperMass 33 32 z.1.val z.2.val :=
    table1ThresholdBlockWeight_le_aliasUpperMass d (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hLo hHi z
  have hAlias := table1Half65Budget4Sample10000_aliasBoundPrecise weight hp hUpper
  let c : ℕ → ℕ → ℕ := fun x y => table1Half65Budget4Sample10000Input.lowerWord 46 33 32 x y
  have hRaw : table1ThresholdPackedObservation 2336 2337 96 33 32 (packedTable1PowerMersenne 2336 2337 46 50 10000) packedBlockRowFast c = (70368679984585,90017279539565) := by
    delta table1ThresholdPackedObservation
    dsimp only [c]
    simpa only [table1Half65Budget4Sample10000Packed] using table1Half65Budget4Sample10000_packedData
  have hCoeff : c = d.lowerWord 46 33 32 := rfl
  have hData := (congrArg (table1ThresholdPackedObservation 2336 2337 96 33 32 (packedTable1PowerMersenne 2336 2337 46 50 10000) packedBlockRowFast) hCoeff).symm.trans hRaw
  have h := table1TypicalThresholdAccuracy_observation d 4 (packedTable1PowerMersenne 2336 2337 46 50 10000) packedBlockRowFast
    (P := 2336) (Q := 2337) (p := 46) (l := 50) (w := 96) (n := 10000)
    (H := 1168) (a := 33) (b := 32)
    (mass := 70368679984585) (dot := 90017279539565)
    (r₁ := 10203/10000) (r₂ := 102067/100000) (τ := 25683624675372/10^18)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hLo hHi (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun c => packedBlockRowFast_eq_packedBlockRow (by decide +kernel) (by decide +kernel) (by decide +kernel) 96 c true)
    (packedTable1PowerMersenne_eq 2336 2337 46 50 10000) hData hAlias
  exact table1TypicalHalfCube_rounded d (k := 4) (m := (10000 : ℕ)/2)
    (p := 46) (mass := 70368679984585) (dot := 90017279539565) (τ := 25683624675372/10^18)
    (by decide +kernel) (by decide +kernel) h (by norm_num [max_def]) (by norm_num [max_def])

end Paper
