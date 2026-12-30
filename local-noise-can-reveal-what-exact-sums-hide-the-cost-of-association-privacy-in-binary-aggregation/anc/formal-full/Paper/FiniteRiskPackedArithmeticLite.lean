import Lean.Elab.Command
import Lean.Elab.Tactic.Decide
import Paper.LatticePackedKernel

set_option autoImplicit false

open Lean Elab Command Term Meta

/-- Record a closed numeral for a C.2 integer check. Each use is accompanied by
a separate theorem relating the recorded numeral to its defining computation. -/
elab "c2_lite_nat_literal " id:ident " := " t:term : command => do
  let natType := Lean.mkConst `Nat
  let value ← Command.liftTermElabM do
    let expression ← Term.elabTermEnsuringType t (some natType)
    Term.synthesizeSyntheticMVarsNoPostponing
    let result ← withTransparency .all (whnf (← instantiateMVars expression))
    match result with
    | .lit (.natVal value) => pure value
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

namespace Paper.C2PackedArithmetic

private def countRow (n a b width r : Nat) : Nat :=
  let base := (2 : Nat)^width
  (b+a*base)^r * (a+b*base)^(n-r)

def priorMass (n a b width : Nat) (weights : Fin (n+1) → Nat) : Nat :=
  (List.ofFn fun r : Fin (n+1) => if weights r = 0 then 0
    else weights r * countRow n a b width r.val).sum

private def digit (width value index : Nat) : Nat :=
  (value >>> (width*index)) &&& ((2 : Nat)^width-1)

private def trim (width start len value : Nat) : Nat :=
  (value >>> (width*start)) &&& (((2 : Nat)^width)^len-1)

def gridSlice (n width scale start len predictive signal : Nat) (grid : List Nat) : Bool :=
  let z := trim width start len predictive
  let u := trim width start len signal
  (List.ofFn fun j : Fin len =>
    let k := start+j.val
    decide (grid[k]?.getD 0 = scale*digit width u j.val / (n*digit width z j.val))).all id

private def binomial (n a b p l m : Nat) : Nat :=
  let Q := (2 : Nat)^p
  let B := (2 : Nat)^(p+l)
  let pair := Q*b/(a+b) + (Q*a/(a+b))*B
  packedPowerLoop (n+1) p l pair Q m

private def binomialProduct (n a b p l : Nat) (r : Fin (n+1)) : Nat :=
  binomial n a b p l r.val * binomial n b a p l (n-r.val)

private def packMassList (base : Nat) (xs : List Nat) : Nat :=
  xs.foldr (fun x acc => x+base*acc) 0

private structure GridComplement where
  constantTerm : Nat
  linearTerm : Nat
  quadraticTerm : Nat

private def makeGridComplement (n s width : Nat) (grid : List Nat) : GridComplement :=
  let B := (2 : Nat)^width
  ⟨ packMassList B (grid.map (fun d => n^2*(s^2-d^2))).reverse,
    packMassList B (grid.map (fun d => 2*n*s*d)).reverse,
    packMassList B (grid.map (fun _ => s^2)).reverse ⟩

private def GridComplement.eval (rule : GridComplement) (r : Nat) : Nat :=
  rule.constantTerm + r*rule.linearTerm - r^2*rule.quadraticTerm

private def reward (n width r : Nat) (rule : GridComplement) (z : Nat) : Nat :=
  ((z*rule.eval r) >>> (width*n)) &&& (2^width-1)

def upperRange (n a b p l s den hi start len : Nat) (grid : List Nat) : Bool :=
  let width := p+l
  let rule := makeGridComplement n s width grid
  let scale := (2^p)^2 * (n*s)^2
  (List.ofFn fun j : Fin len =>
    let r : Fin (n+1) := ⟨(start+j.val)%(n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    let score := reward n width r.val rule (binomialProduct n a b p l r)
    decide ((scale-score)*den ≤ hi*scale)).all id

private def gridLoss (n s width r : Nat) (rule : GridComplement) (z : Nat) : Nat :=
  z % (2^width-1) * (n*s)^2 - reward n width r rule z

def lowerNumerator (n a b p l s : Nat)
    (weights : Fin (n+1) → Nat) (grid : List Nat) : Int :=
  let rule := makeGridComplement n s (p+l) grid
  ((List.ofFn fun r : Fin (n+1) => if weights r = 0 then 0 else
    weights r * gridLoss n s (p+l) r.val rule (binomialProduct n a b p l r)).sum : Nat)

end Paper.C2PackedArithmetic
