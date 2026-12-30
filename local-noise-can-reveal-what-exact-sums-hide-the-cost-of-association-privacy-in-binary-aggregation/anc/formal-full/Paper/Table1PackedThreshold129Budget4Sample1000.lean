import Paper.Table1PackedInput
import Paper.Table1PackedMersenne
import Paper.Table1PackedDivide

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000000

namespace Paper

def table1Threshold129Budget4Sample1000Input : Table1ThresholdWeights :=
  ⟨129, 74, 9463348156785834385974800379356990543542239245843355240624806504439191156046420025042033194583398335963239064307511329295695841, 173327267518057553096592574736593061920047030068596029989828240699569582081197686327096684115394560000000000000000000000000000,
    3081626384066359068471313803129605917763489880988109532145542796086825631538991804570075309254414507924942927129122464305909148300282241, 56441956040555099090847693137326385126507435268444952930563915512617046167620792560491523520704518092226560000000000000000000000000000⟩

def table1Threshold129Budget4Sample1000Packed : ℕ :=
  let coeff := table1Threshold129Budget4Sample1000Input.lowerWord 46 65 64
  let row := packedBlockRow 1024 1025 96 65 64 coeff false
  let reversed := packedBlockRowFast 1024 1025 96 65 64 coeff true
  packedTable1PowerMersenne 1024 1025 46 50 1000 row reversed

private theorem table1Threshold129Budget4Sample1000_packedData_integer :
    packedTable1ObservationDivide 1024 1025 46 50 1000 65 64 (table1Threshold129Budget4Sample1000Input.lowerWord 46 65 64) =
      (70368730289441, 67624708213317) := by
  decide +kernel

theorem table1Threshold129Budget4Sample1000_packedData :
    let z := table1Threshold129Budget4Sample1000Packed
    (z%(2^96-1), packedBlockScoreNumerator 1024 1025 96 z) =
      (70368730289441, 67624708213317) := by
  exact (packedTable1ObservationDivide_eq
    (by decide : 1025*65+1024*64 < 1024*1025) 46 50 1000 (table1Threshold129Budget4Sample1000Input.lowerWord 46 65 64)).symm.trans
    table1Threshold129Budget4Sample1000_packedData_integer

end Paper
