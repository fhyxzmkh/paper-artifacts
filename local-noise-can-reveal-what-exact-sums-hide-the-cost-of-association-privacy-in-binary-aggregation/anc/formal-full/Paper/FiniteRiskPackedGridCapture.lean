import Paper.FiniteRiskPackedGridSlices

set_option autoImplicit false

open Lean Elab Command Term Meta

/-- Define a natural-number candidate as a literal. Equality to the input computation
is checked separately by the kernel before the candidate is used in a proof. -/
elab "c2_nat_literal " id:ident " := " t:term : command => do
  let natType := Lean.mkConst (Name.mkSimple "Nat")
  let value ← Command.liftTermElabM do
    let expression ← Term.elabTermEnsuringType t (some natType)
    Term.synthesizeSyntheticMVarsNoPostponing
    let value ← withTransparency .all (whnf (← instantiateMVars expression))
    match value with
    | .lit (.natVal k) => pure k
    | _ => throwError "expected a closed natural numeral"
  let name := (← getCurrNamespace) ++ id.getId
  Command.liftCoreM <| Lean.addDecl (.defnDecl {
    name := name
    levelParams := []
    type := natType
    value := .lit (.natVal value)
    hints := .abbrev
    safety := .safe
  })

namespace Paper.ScalarRisk

private def trimPackedDigits (width start len x : ℕ) : ℕ :=
  (x >>> (width*start)) &&& (((2 : ℕ)^width)^len-1)

private theorem packedPredDigit_trim (width start len z j : ℕ) (hj : j < len) :
    packedPredDigit width (trimPackedDigits width start len z) j =
      packedPredDigit width z (start+j) := by
  apply Nat.eq_of_testBit_eq
  intro t
  unfold packedPredDigit trimPackedDigits
  rw [← pow_mul]
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases ht : t < width
  · have hBound : width*j+t < width*len := by
      calc
        _ < width*j+width := Nat.add_lt_add_left ht _
        _ = width*(j+1) := by rw [Nat.mul_succ]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj)
    have hIndex : width*start+(width*j+t) = width*(start+j)+t := by rw [Nat.mul_add]; omega
    simp only [hBound, ht, hIndex, decide_true, Bool.and_true]
  · simp only [ht, decide_false, Bool.and_false]

def packedWeightedGridSliceFromTotals (n width s i len z u : ℕ) (grid : List ℕ) : Bool :=
  let z' := trimPackedDigits width i len z
  let u' := trimPackedDigits width i len u
  (List.ofFn fun j : Fin len =>
    let k := i+j.val
    decide (grid[k]?.getD 0 = s*packedPredDigit width u' j.val / (n*packedPredDigit width z' j.val))).all id

theorem packedWeightedGridSlice_eq_fromTotals {n a b width s i len z u : ℕ}
    (w : Fin (n+1) → ℕ) (grid : List ℕ)
    (hz : z = packedPriorMass n a b width w)
    (hu : u = packedPriorMass n a b width (fun r => w r*r.val)) :
    packedWeightedGridSlice n a b width s i len w grid =
      packedWeightedGridSliceFromTotals n width s i len z u grid := by
  rw [hz,hu]
  simp only [packedWeightedGridSlice, packedWeightedGridSliceFromTotals]
  congr 1
  apply congrArg List.ofFn
  funext j
  simp only [packedPredDigit_trim _ _ _ _ _ j.isLt]


end Paper.ScalarRisk


