import Paper.Table1PackedInput

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000000

namespace Paper

def table1Threshold17Budget1Input : Table1ThresholdWeights :=
  ⟨17,10,55464002213405654539818183437977,20404066139399312202792960000000,
    7450664297334159593182242641834911,2740946218059307605908520960000000⟩

def table1Threshold17Budget1Packed : ℕ :=
  let a := table1Threshold17Budget1Input.lowerWord 55 9 8
  let row := packedBlockRow 512 513 112 9 8 a false
  let reversed := packedBlockRow 512 513 112 9 8 a true
  packedTable1Power 512 513 55 57 1000 row reversed

theorem table1Threshold17Budget1_packedData :
    let z := table1Threshold17Budget1Packed
    (z%(2^112-1), packedBlockScoreNumerator 512 513 112 z) =
      (36028797017075310,35510698075472356) := by
  decide +kernel

end Paper

