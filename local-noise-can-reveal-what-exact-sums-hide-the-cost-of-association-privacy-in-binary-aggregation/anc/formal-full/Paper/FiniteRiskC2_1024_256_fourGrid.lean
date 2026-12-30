import Paper.FiniteRiskC2_1024_256_fourGridTotals

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2GridSlice_1024_256_four_0 :
    packedWeightedGridSlice 1024 10492723 9256441 24878 (10^11) 0 128
      c2PriorWeights_1024_256_four c2Grid_1024_256_four = true := by
  rw [packedWeightedGridSlice_eq_fromTotals c2PriorWeights_1024_256_four c2Grid_1024_256_four c2PackedPredictive_1024_256_four_eq c2PackedSignal_1024_256_four_eq]
  decide +kernel

theorem c2GridSlice_1024_256_four_128 :
    packedWeightedGridSlice 1024 10492723 9256441 24878 (10^11) 128 128
      c2PriorWeights_1024_256_four c2Grid_1024_256_four = true := by
  rw [packedWeightedGridSlice_eq_fromTotals c2PriorWeights_1024_256_four c2Grid_1024_256_four c2PackedPredictive_1024_256_four_eq c2PackedSignal_1024_256_four_eq]
  decide +kernel

theorem c2GridSlice_1024_256_four_256 :
    packedWeightedGridSlice 1024 10492723 9256441 24878 (10^11) 256 128
      c2PriorWeights_1024_256_four c2Grid_1024_256_four = true := by
  rw [packedWeightedGridSlice_eq_fromTotals c2PriorWeights_1024_256_four c2Grid_1024_256_four c2PackedPredictive_1024_256_four_eq c2PackedSignal_1024_256_four_eq]
  decide +kernel

theorem c2GridSlice_1024_256_four_384 :
    packedWeightedGridSlice 1024 10492723 9256441 24878 (10^11) 384 128
      c2PriorWeights_1024_256_four c2Grid_1024_256_four = true := by
  rw [packedWeightedGridSlice_eq_fromTotals c2PriorWeights_1024_256_four c2Grid_1024_256_four c2PackedPredictive_1024_256_four_eq c2PackedSignal_1024_256_four_eq]
  decide +kernel

theorem c2GridSlice_1024_256_four_512 :
    packedWeightedGridSlice 1024 10492723 9256441 24878 (10^11) 512 128
      c2PriorWeights_1024_256_four c2Grid_1024_256_four = true := by
  rw [packedWeightedGridSlice_eq_fromTotals c2PriorWeights_1024_256_four c2Grid_1024_256_four c2PackedPredictive_1024_256_four_eq c2PackedSignal_1024_256_four_eq]
  decide +kernel

theorem c2GridSlice_1024_256_four_640 :
    packedWeightedGridSlice 1024 10492723 9256441 24878 (10^11) 640 128
      c2PriorWeights_1024_256_four c2Grid_1024_256_four = true := by
  rw [packedWeightedGridSlice_eq_fromTotals c2PriorWeights_1024_256_four c2Grid_1024_256_four c2PackedPredictive_1024_256_four_eq c2PackedSignal_1024_256_four_eq]
  decide +kernel

theorem c2GridSlice_1024_256_four_768 :
    packedWeightedGridSlice 1024 10492723 9256441 24878 (10^11) 768 128
      c2PriorWeights_1024_256_four c2Grid_1024_256_four = true := by
  rw [packedWeightedGridSlice_eq_fromTotals c2PriorWeights_1024_256_four c2Grid_1024_256_four c2PackedPredictive_1024_256_four_eq c2PackedSignal_1024_256_four_eq]
  decide +kernel

theorem c2GridSlice_1024_256_four_896 :
    packedWeightedGridSlice 1024 10492723 9256441 24878 (10^11) 896 128
      c2PriorWeights_1024_256_four c2Grid_1024_256_four = true := by
  rw [packedWeightedGridSlice_eq_fromTotals c2PriorWeights_1024_256_four c2Grid_1024_256_four c2PackedPredictive_1024_256_four_eq c2PackedSignal_1024_256_four_eq]
  decide +kernel

theorem c2GridSlice_1024_256_four_1024 :
    packedWeightedGridSlice 1024 10492723 9256441 24878 (10^11) 1024 1
      c2PriorWeights_1024_256_four c2Grid_1024_256_four = true := by
  rw [packedWeightedGridSlice_eq_fromTotals c2PriorWeights_1024_256_four c2Grid_1024_256_four c2PackedPredictive_1024_256_four_eq c2PackedSignal_1024_256_four_eq]
  decide +kernel

theorem c2GridWitness_1024_256_four :
    c2Grid_1024_256_four = List.ofFn (integralWeightedRule 1024 10492723 9256441 (10^11) c2PriorWeights_1024_256_four) := by
  refine weightedGrid_eq_of_coordinates c2PriorWeights_1024_256_four c2Grid_1024_256_four (by decide +kernel) ?_
  intro k
  have hK := k.isLt
  by_cases h0 : k.val < 128
  · exact packedWeightedGridSlice_sound (width := 24878) (i := 0) (len := 128)
      c2PriorWeights_1024_256_four c2Grid_1024_256_four c2Width_1024_256_four.2.1 (by decide) c2GridSlice_1024_256_four_0 k (by omega) (by omega)
  by_cases h128 : k.val < 256
  · exact packedWeightedGridSlice_sound (width := 24878) (i := 128) (len := 128)
      c2PriorWeights_1024_256_four c2Grid_1024_256_four c2Width_1024_256_four.2.1 (by decide) c2GridSlice_1024_256_four_128 k (by omega) (by omega)
  by_cases h256 : k.val < 384
  · exact packedWeightedGridSlice_sound (width := 24878) (i := 256) (len := 128)
      c2PriorWeights_1024_256_four c2Grid_1024_256_four c2Width_1024_256_four.2.1 (by decide) c2GridSlice_1024_256_four_256 k (by omega) (by omega)
  by_cases h384 : k.val < 512
  · exact packedWeightedGridSlice_sound (width := 24878) (i := 384) (len := 128)
      c2PriorWeights_1024_256_four c2Grid_1024_256_four c2Width_1024_256_four.2.1 (by decide) c2GridSlice_1024_256_four_384 k (by omega) (by omega)
  by_cases h512 : k.val < 640
  · exact packedWeightedGridSlice_sound (width := 24878) (i := 512) (len := 128)
      c2PriorWeights_1024_256_four c2Grid_1024_256_four c2Width_1024_256_four.2.1 (by decide) c2GridSlice_1024_256_four_512 k (by omega) (by omega)
  by_cases h640 : k.val < 768
  · exact packedWeightedGridSlice_sound (width := 24878) (i := 640) (len := 128)
      c2PriorWeights_1024_256_four c2Grid_1024_256_four c2Width_1024_256_four.2.1 (by decide) c2GridSlice_1024_256_four_640 k (by omega) (by omega)
  by_cases h768 : k.val < 896
  · exact packedWeightedGridSlice_sound (width := 24878) (i := 768) (len := 128)
      c2PriorWeights_1024_256_four c2Grid_1024_256_four c2Width_1024_256_four.2.1 (by decide) c2GridSlice_1024_256_four_768 k (by omega) (by omega)
  by_cases h896 : k.val < 1024
  · exact packedWeightedGridSlice_sound (width := 24878) (i := 896) (len := 128)
      c2PriorWeights_1024_256_four c2Grid_1024_256_four c2Width_1024_256_four.2.1 (by decide) c2GridSlice_1024_256_four_896 k (by omega) (by omega)
  exact packedWeightedGridSlice_sound (width := 24878) (i := 1024) (len := 1)
    c2PriorWeights_1024_256_four c2Grid_1024_256_four c2Width_1024_256_four.2.1 (by decide) c2GridSlice_1024_256_four_1024 k (by omega) (by omega)

end Paper
