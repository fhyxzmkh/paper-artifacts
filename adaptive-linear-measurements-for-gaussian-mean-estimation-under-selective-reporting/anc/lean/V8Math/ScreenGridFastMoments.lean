import V8Math.ScreenGridRoundedCell

set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace V8.RealModel.ScreenGrid

def forwardExcess (n k j num den : ℕ) : ℕ → IntRange × (ℕ × ℕ)
  | 0 => (powerRange (den-num) den n,(0,0))
  | i+1 =>
    let p := forwardExcess n k j num den i
    let w := k^j-i^j
    (p.1.ratio ((n-i)*num) ((i+1)*(den-num)),(p.2.1+w*p.1.lower,p.2.2+w*p.1.upper))

theorem forwardExcess_eq (n k j num den i : ℕ) :
    forwardExcess n k j num den i = (massRange n num den i,excess n k j num den i) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [forwardExcess,ih,massRange,excess]

def fastCappRange (n k j num den : ℕ) : MomentRange :=
  let e := (forwardExcess n k j num den k).2
  let target := (k^j*precision:ℕ)
  let lo := (target:ℤ)-e.2
  let hi := (target:ℤ)-e.1
  let divisor : ℤ := 10^76
  ⟨lo/divisor,-((-hi)/divisor)⟩

theorem fastCappRange_eq (n k j num den : ℕ) :
    fastCappRange n k j num den = cappRange n k j num den := by
  simp only [fastCappRange,cappRange,forwardExcess_eq]

def fastRoundedGridCell (n k i : ℕ) (row : CellEndpoint) : RoundedGridCell :=
  let u := cellMassNumerator i
  let v := cellMassNumerator (i+1)
  let d := cellMassDenominator n
  let Wa := fastCappRange n k 1 u d
  let Wb := fastCappRange n k 1 v d
  let Ta := fastCappRange n k 2 u d
  let Tb := fastCappRange n k 2 v d
  let Za := fastCappRange (n-1) (k-1) 1 u d
  let Zb := fastCappRange (n-1) (k-1) 1 v d
  ⟨row.lower,row.upper,v-u,Wb.lower-Wa.upper,Zb.upper-Za.lower,
    gridDenominator*(Tb.upper-Ta.lower)-2*u*(Zb.lower-Za.upper)⟩

theorem fastRoundedGridCell_eq (n k i : ℕ) (row : CellEndpoint) :
    fastRoundedGridCell n k i row = roundedGridCell n k i row := by
  simp only [fastRoundedGridCell,roundedGridCell,fastCappRange_eq]

def fastRoundedRows (n k : ℕ) : ℕ → List CellEndpoint → List RoundedGridCell
  | _, [] => []
  | i, row::rows => fastRoundedGridCell n k i row::fastRoundedRows n k (i+1) rows

theorem fastRoundedRows_append (n k i : ℕ) (a b : List CellEndpoint) :
    fastRoundedRows n k i (a++b) =
      fastRoundedRows n k i a ++ fastRoundedRows n k (i+a.length) b := by
  induction a generalizing i with
  | nil => rfl
  | cons x a ih =>
    simp only [List.cons_append,fastRoundedRows,ih,List.length_cons,← Nat.add_assoc,Nat.add_right_comm i]

end V8.RealModel.ScreenGrid