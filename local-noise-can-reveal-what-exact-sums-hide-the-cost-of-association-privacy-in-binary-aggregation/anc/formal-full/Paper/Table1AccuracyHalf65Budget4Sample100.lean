import Paper.Table1AccuracyRowsCore
import Paper.Table1AliasHalf65Rows
import Paper.Table1AliasWeightBridge
import Paper.Table1HalfCubeThreshold
import Paper.Table1PackedHalf65Budget4Sample100

set_option autoImplicit false

namespace Paper

attribute [local irreducible] packedTable1Power packedBlockRow packedBlockRowFast packedBlockScoreNumerator originalTable1Accuracy

theorem table1Half65Budget4Sample100_accuracy_rounding :
    let accuracy := originalTable1Accuracy
      (halfCubeMask (ε := ((4 : ℕ) : ℝ)) (Nat.cast_nonneg 4) (show Odd 65 by decide)) ((100 : ℕ)/2)
      (table1TypicalLeft 65) (table1TypicalRight 65)
    (12797/20000 : ℝ) < accuracy ∧ accuracy < (12799/20000 : ℝ) := by
  dsimp only
  let d := table1Half65Budget4Sample100Input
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
      weight z ≤ table1Half65Budget4Sample100AliasInput.aliasUpperMass 33 32 z.1.val z.2.val :=
    table1ThresholdBlockWeight_le_aliasUpperMass d (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hLo hHi z
  have hAlias := table1Half65Budget4Sample100_aliasBoundPrecise weight hp hUpper
  let c : ℕ → ℕ → ℕ := fun x y => table1Half65Budget4Sample100Input.lowerWord 55 33 32 x y
  have hRaw : table1ThresholdPackedObservation 384 385 112 33 32 (packedTable1Power 384 385 55 57 100) packedBlockRowFast c = (36028797018475917,46107201817900715) := by
    delta table1ThresholdPackedObservation
    dsimp only [c]
    simpa only [table1Half65Budget4Sample100Packed] using table1Half65Budget4Sample100_packedData
  have hCoeff : c = d.lowerWord 55 33 32 := rfl
  have hData := (congrArg (table1ThresholdPackedObservation 384 385 112 33 32 (packedTable1Power 384 385 55 57 100) packedBlockRowFast) hCoeff).symm.trans hRaw
  have h := table1TypicalThresholdAccuracy_observation d 4 (packedTable1Power 384 385 55 57 100) packedBlockRowFast
    (P := 384) (Q := 385) (p := 55) (l := 57) (w := 112) (n := 100)
    (H := 192) (a := 33) (b := 32)
    (mass := 36028797018475917) (dot := 46107201817900715)
    (r₁ := 1067/800) (r₂ := 133971/100000) (τ := 75941/10^18)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hLo hHi (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun c => packedBlockRowFast_eq_packedBlockRow (by decide +kernel) (by decide +kernel) (by decide +kernel) 112 c true)
    (fun _ _ => rfl) hData hAlias
  exact table1TypicalHalfCube_rounded d (k := 4) (m := (100 : ℕ)/2)
    (p := 55) (mass := 36028797018475917) (dot := 46107201817900715) (τ := 75941/10^18)
    (by decide +kernel) (by decide +kernel) h (by norm_num [max_def]) (by norm_num [max_def])

end Paper
