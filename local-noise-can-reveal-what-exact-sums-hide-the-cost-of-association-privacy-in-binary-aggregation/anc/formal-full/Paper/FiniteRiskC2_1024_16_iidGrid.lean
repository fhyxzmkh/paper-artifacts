import Paper.FiniteRiskC2_1024_16_iidGridData
import Paper.FiniteRiskC2_1024_16_iidLiteSlice0
import Paper.FiniteRiskC2_1024_16_iidLiteSlice128
import Paper.FiniteRiskC2_1024_16_iidLiteSlice256
import Paper.FiniteRiskC2_1024_16_iidLiteSlice384
import Paper.FiniteRiskC2_1024_16_iidLiteSlice512
import Paper.FiniteRiskC2_1024_16_iidLiteSlice640
import Paper.FiniteRiskC2_1024_16_iidLiteSlice768
import Paper.FiniteRiskC2_1024_16_iidLiteSlice896
import Paper.FiniteRiskC2_1024_16_iidLiteSlice1024
import Paper.FiniteRiskPackedArithmeticBridge

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2PackedPredictive_1024_16_iid_eq : c2LitePackedPredictive_1024_16_iid = packedPriorMass 1024 22401535 17446333 25915 c2PriorWeights_1024_16_iid := by
  rw [← C2PackedArithmetic.priorMass_eq]
  exact c2LitePackedPredictive_1024_16_iid_eq

theorem c2PackedSignal_1024_16_iid_eq : c2LitePackedSignal_1024_16_iid = packedPriorMass 1024 22401535 17446333 25915 (fun r => c2PriorWeights_1024_16_iid r*r.val) := by
  rw [← C2PackedArithmetic.priorMass_eq]
  exact c2LitePackedSignal_1024_16_iid_eq

theorem c2GridSlice_1024_16_iid_0 :
    packedWeightedGridSlice 1024 22401535 17446333 25915 (10^11) 0 128
      c2PriorWeights_1024_16_iid c2Grid_1024_16_iid = true := by
  rw [packedWeightedGridSlice_eq_fromTotals c2PriorWeights_1024_16_iid c2Grid_1024_16_iid
    c2PackedPredictive_1024_16_iid_eq c2PackedSignal_1024_16_iid_eq, ← C2PackedArithmetic.gridSlice_eq]
  exact c2LiteGridSlice_1024_16_iid_0

theorem c2GridSlice_1024_16_iid_128 :
    packedWeightedGridSlice 1024 22401535 17446333 25915 (10^11) 128 128
      c2PriorWeights_1024_16_iid c2Grid_1024_16_iid = true := by
  rw [packedWeightedGridSlice_eq_fromTotals c2PriorWeights_1024_16_iid c2Grid_1024_16_iid
    c2PackedPredictive_1024_16_iid_eq c2PackedSignal_1024_16_iid_eq, ← C2PackedArithmetic.gridSlice_eq]
  exact c2LiteGridSlice_1024_16_iid_128

theorem c2GridSlice_1024_16_iid_256 :
    packedWeightedGridSlice 1024 22401535 17446333 25915 (10^11) 256 128
      c2PriorWeights_1024_16_iid c2Grid_1024_16_iid = true := by
  rw [packedWeightedGridSlice_eq_fromTotals c2PriorWeights_1024_16_iid c2Grid_1024_16_iid
    c2PackedPredictive_1024_16_iid_eq c2PackedSignal_1024_16_iid_eq, ← C2PackedArithmetic.gridSlice_eq]
  exact c2LiteGridSlice_1024_16_iid_256

theorem c2GridSlice_1024_16_iid_384 :
    packedWeightedGridSlice 1024 22401535 17446333 25915 (10^11) 384 128
      c2PriorWeights_1024_16_iid c2Grid_1024_16_iid = true := by
  rw [packedWeightedGridSlice_eq_fromTotals c2PriorWeights_1024_16_iid c2Grid_1024_16_iid
    c2PackedPredictive_1024_16_iid_eq c2PackedSignal_1024_16_iid_eq, ← C2PackedArithmetic.gridSlice_eq]
  exact c2LiteGridSlice_1024_16_iid_384

theorem c2GridSlice_1024_16_iid_512 :
    packedWeightedGridSlice 1024 22401535 17446333 25915 (10^11) 512 128
      c2PriorWeights_1024_16_iid c2Grid_1024_16_iid = true := by
  rw [packedWeightedGridSlice_eq_fromTotals c2PriorWeights_1024_16_iid c2Grid_1024_16_iid
    c2PackedPredictive_1024_16_iid_eq c2PackedSignal_1024_16_iid_eq, ← C2PackedArithmetic.gridSlice_eq]
  exact c2LiteGridSlice_1024_16_iid_512

theorem c2GridSlice_1024_16_iid_640 :
    packedWeightedGridSlice 1024 22401535 17446333 25915 (10^11) 640 128
      c2PriorWeights_1024_16_iid c2Grid_1024_16_iid = true := by
  rw [packedWeightedGridSlice_eq_fromTotals c2PriorWeights_1024_16_iid c2Grid_1024_16_iid
    c2PackedPredictive_1024_16_iid_eq c2PackedSignal_1024_16_iid_eq, ← C2PackedArithmetic.gridSlice_eq]
  exact c2LiteGridSlice_1024_16_iid_640

theorem c2GridSlice_1024_16_iid_768 :
    packedWeightedGridSlice 1024 22401535 17446333 25915 (10^11) 768 128
      c2PriorWeights_1024_16_iid c2Grid_1024_16_iid = true := by
  rw [packedWeightedGridSlice_eq_fromTotals c2PriorWeights_1024_16_iid c2Grid_1024_16_iid
    c2PackedPredictive_1024_16_iid_eq c2PackedSignal_1024_16_iid_eq, ← C2PackedArithmetic.gridSlice_eq]
  exact c2LiteGridSlice_1024_16_iid_768

theorem c2GridSlice_1024_16_iid_896 :
    packedWeightedGridSlice 1024 22401535 17446333 25915 (10^11) 896 128
      c2PriorWeights_1024_16_iid c2Grid_1024_16_iid = true := by
  rw [packedWeightedGridSlice_eq_fromTotals c2PriorWeights_1024_16_iid c2Grid_1024_16_iid
    c2PackedPredictive_1024_16_iid_eq c2PackedSignal_1024_16_iid_eq, ← C2PackedArithmetic.gridSlice_eq]
  exact c2LiteGridSlice_1024_16_iid_896

theorem c2GridSlice_1024_16_iid_1024 :
    packedWeightedGridSlice 1024 22401535 17446333 25915 (10^11) 1024 1
      c2PriorWeights_1024_16_iid c2Grid_1024_16_iid = true := by
  rw [packedWeightedGridSlice_eq_fromTotals c2PriorWeights_1024_16_iid c2Grid_1024_16_iid
    c2PackedPredictive_1024_16_iid_eq c2PackedSignal_1024_16_iid_eq, ← C2PackedArithmetic.gridSlice_eq]
  exact c2LiteGridSlice_1024_16_iid_1024

theorem c2GridWitness_1024_16_iid :
    c2Grid_1024_16_iid = List.ofFn (integralWeightedRule 1024 22401535 17446333 (10^11) c2PriorWeights_1024_16_iid) := by
  refine weightedGrid_eq_of_coordinates c2PriorWeights_1024_16_iid c2Grid_1024_16_iid (by decide +kernel) ?_
  intro k
  have hK := k.isLt
  by_cases h0 : k.val < 128
  · exact packedWeightedGridSlice_sound (width := 25915) (i := 0) (len := 128)
      c2PriorWeights_1024_16_iid c2Grid_1024_16_iid c2Width_1024_16_iid.2.1 (by decide) c2GridSlice_1024_16_iid_0 k (by omega) (by omega)
  by_cases h128 : k.val < 256
  · exact packedWeightedGridSlice_sound (width := 25915) (i := 128) (len := 128)
      c2PriorWeights_1024_16_iid c2Grid_1024_16_iid c2Width_1024_16_iid.2.1 (by decide) c2GridSlice_1024_16_iid_128 k (by omega) (by omega)
  by_cases h256 : k.val < 384
  · exact packedWeightedGridSlice_sound (width := 25915) (i := 256) (len := 128)
      c2PriorWeights_1024_16_iid c2Grid_1024_16_iid c2Width_1024_16_iid.2.1 (by decide) c2GridSlice_1024_16_iid_256 k (by omega) (by omega)
  by_cases h384 : k.val < 512
  · exact packedWeightedGridSlice_sound (width := 25915) (i := 384) (len := 128)
      c2PriorWeights_1024_16_iid c2Grid_1024_16_iid c2Width_1024_16_iid.2.1 (by decide) c2GridSlice_1024_16_iid_384 k (by omega) (by omega)
  by_cases h512 : k.val < 640
  · exact packedWeightedGridSlice_sound (width := 25915) (i := 512) (len := 128)
      c2PriorWeights_1024_16_iid c2Grid_1024_16_iid c2Width_1024_16_iid.2.1 (by decide) c2GridSlice_1024_16_iid_512 k (by omega) (by omega)
  by_cases h640 : k.val < 768
  · exact packedWeightedGridSlice_sound (width := 25915) (i := 640) (len := 128)
      c2PriorWeights_1024_16_iid c2Grid_1024_16_iid c2Width_1024_16_iid.2.1 (by decide) c2GridSlice_1024_16_iid_640 k (by omega) (by omega)
  by_cases h768 : k.val < 896
  · exact packedWeightedGridSlice_sound (width := 25915) (i := 768) (len := 128)
      c2PriorWeights_1024_16_iid c2Grid_1024_16_iid c2Width_1024_16_iid.2.1 (by decide) c2GridSlice_1024_16_iid_768 k (by omega) (by omega)
  by_cases h896 : k.val < 1024
  · exact packedWeightedGridSlice_sound (width := 25915) (i := 896) (len := 128)
      c2PriorWeights_1024_16_iid c2Grid_1024_16_iid c2Width_1024_16_iid.2.1 (by decide) c2GridSlice_1024_16_iid_896 k (by omega) (by omega)
  exact packedWeightedGridSlice_sound (width := 25915) (i := 1024) (len := 1)
    c2PriorWeights_1024_16_iid c2Grid_1024_16_iid c2Width_1024_16_iid.2.1 (by decide) c2GridSlice_1024_16_iid_1024 k (by omega) (by omega)

end Paper

