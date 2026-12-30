import Paper.FiniteRiskPackedArithmeticLite
import Paper.FiniteRiskPackedBinomialRewardLower
import Paper.FiniteRiskPackedGridCapture

set_option autoImplicit false

namespace Paper.C2PackedArithmetic

open ScalarRisk

theorem priorMass_eq (n a b width : ℕ) (weights : Fin (n+1) → ℕ) :
    priorMass n a b width weights = packedPriorMass n a b width weights := rfl

theorem gridSlice_eq (n width s start len z u : ℕ) (grid : List ℕ) :
    gridSlice n width s start len z u grid =
      packedWeightedGridSliceFromTotals n width s start len z u grid := rfl

theorem upperRange_eq (n a b p l s den hi start len : ℕ) (grid : List ℕ) :
    upperRange n a b p l s den hi start len grid =
      packedBinomialRewardUpperRange n a b p l s den hi start len grid := rfl

theorem lowerNumerator_eq (n a b p l s : ℕ) (weights : Fin (n+1) → ℕ) (grid : List ℕ) :
    lowerNumerator n a b p l s weights grid =
      packedBinomialBayesNumeratorFast n a b p l s weights grid := rfl

end Paper.C2PackedArithmetic
