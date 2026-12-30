import Paper.Table1PackedInput

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000000

namespace Paper

def table1Threshold17Budget2Sample1000Input : Table1ThresholdWeights :=
  ⟨17, 11, 3076255541528667345957543001248867654658571414193385863405852529, 416325915020981552512954122962462246012024625561600000000000000,
    55512398471569926109957622365536381814823943646405413652976978377921, 7512786170293621440230707350690058990285211934759321600000000000000⟩

def table1Threshold17Budget2Sample1000Packed : ℕ :=
  let coeff := table1Threshold17Budget2Sample1000Input.lowerWord 55 9 8
  let row := packedBlockRow 512 513 112 9 8 coeff false
  let reversed := packedBlockRowFast 512 513 112 9 8 coeff true
  packedTable1Power 512 513 55 57 1000 row reversed

theorem table1Threshold17Budget2Sample1000_packedData :
    let z := table1Threshold17Budget2Sample1000Packed
    (z%(2^112-1), packedBlockScoreNumerator 512 513 112 z) =
      (36028797017018682, 33898063719501998) := by
  decide +kernel

end Paper
