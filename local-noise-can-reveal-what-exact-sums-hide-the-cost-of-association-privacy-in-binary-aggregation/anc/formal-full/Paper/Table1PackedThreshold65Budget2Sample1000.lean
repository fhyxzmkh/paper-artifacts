import Paper.Table1PackedInput
import Paper.Table1PackedMersenne

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000000

namespace Paper

def table1Threshold65Budget2Sample1000Input : Table1ThresholdWeights :=
  ⟨65, 36, 3076255541528667345957543001248867654658571414193385863405852529, 416325915020981552512954122962462246012024625561600000000000000,
    55512398471569926109957622365536381814823943646405413652976978377921, 7512786170293621440230707350690058990285211934759321600000000000000⟩

def table1Threshold65Budget2Sample1000Packed : ℕ :=
  let coeff := table1Threshold65Budget2Sample1000Input.lowerWord 55 33 32
  let row := packedBlockRow 1024 1025 112 33 32 coeff false
  let reversed := packedBlockRowFast 1024 1025 112 33 32 coeff true
  packedTable1PowerMersenne 1024 1025 55 57 1000 row reversed

theorem table1Threshold65Budget2Sample1000_packedData :
    let z := table1Threshold65Budget2Sample1000Packed
    (z%(2^112-1), packedBlockScoreNumerator 1024 1025 112 z) =
      (36028797010685952, 36329726061347762) := by
  decide +kernel

end Paper
