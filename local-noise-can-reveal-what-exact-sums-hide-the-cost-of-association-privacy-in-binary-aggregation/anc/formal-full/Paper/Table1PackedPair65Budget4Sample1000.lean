import Paper.Table1PackedInput
import Paper.Table1PairwiseRows

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000000

namespace Paper

def table1Pair65Budget4Sample1000Packed : ℕ :=
  let d := table1PairwiseData4
  let coeff := fun i j => 2^55 * Nat.fast_choose 33 i * Nat.fast_choose 32 j *
    d.densityNumerator (65 - (i+j)) / (d.denominator*2^65)
  let row := packedBlockRow 1024 1025 112 33 32 coeff false
  let reversed := packedBlockRowFast 1024 1025 112 33 32 coeff true
  packedTable1Power 1024 1025 55 57 1000 row reversed

theorem table1Pair65Budget4Sample1000_packedData :
    let z := table1Pair65Budget4Sample1000Packed
    (z%(2^112-1), packedBlockScoreNumerator 1024 1025 112 z) =
      (36028797010135825, 36036603905285967) := by
  decide +kernel

end Paper
