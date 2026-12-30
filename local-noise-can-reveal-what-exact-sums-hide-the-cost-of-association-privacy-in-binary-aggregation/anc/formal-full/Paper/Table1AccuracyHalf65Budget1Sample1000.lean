import Paper.Table1AccuracyRowsCore
import Paper.Table1AliasHalf65Rows
import Paper.Table1AliasWeightBridge
import Paper.Table1HalfCubeThreshold
import Paper.Table1PackedHalf65Budget1Sample1000

set_option autoImplicit false

namespace Paper

attribute [local irreducible] packedTable1Power packedBlockRow packedBlockRowFast packedBlockScoreNumerator originalTable1Accuracy

theorem table1Half65Budget1Sample1000_accuracy_rounding :
    let accuracy := originalTable1Accuracy
      (halfCubeMask (ε := ((1 : ℕ) : ℝ)) (Nat.cast_nonneg 1) (show Odd 65 by decide)) ((1000 : ℕ)/2)
      (table1TypicalLeft 65) (table1TypicalRight 65)
    (10467/20000 : ℝ) < accuracy ∧ accuracy < (10469/20000 : ℝ) := by
  dsimp only
  let d := table1Half65Budget1Sample1000Input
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
      weight z ≤ table1Half65Budget1Sample1000AliasInput.aliasUpperMass 33 32 z.1.val z.2.val :=
    table1ThresholdBlockWeight_le_aliasUpperMass d (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hLo hHi z
  have hAlias := table1Half65Budget1Sample1000_aliasBoundPrecise weight hp hUpper
  let c : ℕ → ℕ → ℕ := fun x y => table1Half65Budget1Sample1000Input.lowerWord 55 33 32 x y
  have hRaw : table1ThresholdPackedObservation 1024 1025 112 33 32 (packedTable1Power 1024 1025 55 57 1000) packedBlockRowFast c = (36028797010897328,37717868448606184) := by
    delta table1ThresholdPackedObservation
    dsimp only [c]
    simpa only [table1Half65Budget1Sample1000Packed] using table1Half65Budget1Sample1000_packedData
  have hCoeff : c = d.lowerWord 55 33 32 := rfl
  have hData := (congrArg (table1ThresholdPackedObservation 1024 1025 112 33 32 (packedTable1Power 1024 1025 55 57 1000) packedBlockRowFast) hCoeff).symm.trans hRaw
  have h := table1TypicalThresholdAccuracy_observation d 1 (packedTable1Power 1024 1025 55 57 1000) packedBlockRowFast
    (P := 1024) (Q := 1025) (p := 55) (l := 57) (w := 112) (n := 1000)
    (H := 512) (a := 33) (b := 32)
    (mass := 36028797010897328) (dot := 37717868448606184)
    (r₁ := 10667/10000) (r₂ := 106863/100000) (τ := 126276620793/10^18)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hL hLo hHi (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun c => packedBlockRowFast_eq_packedBlockRow (by decide +kernel) (by decide +kernel) (by decide +kernel) 112 c true)
    (fun _ _ => rfl) hData hAlias
  exact table1TypicalHalfCube_rounded d (k := 1) (m := (1000 : ℕ)/2)
    (p := 55) (mass := 36028797010897328) (dot := 37717868448606184) (τ := 126276620793/10^18)
    (by decide +kernel) (by decide +kernel) h (by norm_num [max_def]) (by norm_num [max_def])

end Paper
