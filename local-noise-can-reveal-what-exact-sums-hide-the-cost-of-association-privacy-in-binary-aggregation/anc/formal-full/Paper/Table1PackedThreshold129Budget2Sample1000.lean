import Paper.Table1PackedInput
import Paper.Table1PackedMersenne
import Paper.Table1PackedDivide

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000000

namespace Paper

def table1Threshold129Budget2Sample1000Input : Table1ThresholdWeights :=
  ⟨129, 69, 3076255541528667345957543001248867654658571414193385863405852529, 416325915020981552512954122962462246012024625561600000000000000,
    55512398471569926109957622365536381814823943646405413652976978377921, 7512786170293621440230707350690058990285211934759321600000000000000⟩

def table1Threshold129Budget2Sample1000Packed : ℕ :=
  let coeff := table1Threshold129Budget2Sample1000Input.lowerWord 46 65 64
  let row := packedBlockRow 960 961 96 65 64 coeff false
  let reversed := packedBlockRowFast 960 961 96 65 64 coeff true
  packedTable1PowerMersenne 960 961 46 50 1000 row reversed

private theorem table1Threshold129Budget2Sample1000_packedData_integer :
    packedTable1ObservationDivide 960 961 46 50 1000 65 64 (table1Threshold129Budget2Sample1000Input.lowerWord 46 65 64) =
      (70368731162642, 71739101624310) := by
  decide +kernel

theorem table1Threshold129Budget2Sample1000_packedData :
    let z := table1Threshold129Budget2Sample1000Packed
    (z%(2^96-1), packedBlockScoreNumerator 960 961 96 z) =
      (70368731162642, 71739101624310) := by
  exact (packedTable1ObservationDivide_eq
    (by decide : 961*65+960*64 < 960*961) 46 50 1000 (table1Threshold129Budget2Sample1000Input.lowerWord 46 65 64)).symm.trans
    table1Threshold129Budget2Sample1000_packedData_integer

end Paper
