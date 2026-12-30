import Paper.Table1PackedInput
import Paper.Table1PackedMersenne

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000000

namespace Paper

def table1Threshold65Budget1Sample1000Input : Table1ThresholdWeights :=
  ⟨65, 35, 55464002213405654539818183437977, 20404066139399312202792960000000,
    7450664297334159593182242641834911, 2740946218059307605908520960000000⟩

def table1Threshold65Budget1Sample1000Packed : ℕ :=
  let coeff := table1Threshold65Budget1Sample1000Input.lowerWord 55 33 32
  let row := packedBlockRow 1024 1025 112 33 32 coeff false
  let reversed := packedBlockRowFast 1024 1025 112 33 32 coeff true
  packedTable1PowerMersenne 1024 1025 55 57 1000 row reversed

theorem table1Threshold65Budget1Sample1000_packedData :
    let z := table1Threshold65Budget1Sample1000Packed
    (z%(2^112-1), packedBlockScoreNumerator 1024 1025 112 z) =
      (36028797010541555, 35550678334297519) := by
  decide +kernel

end Paper
