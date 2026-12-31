import V8Math.ScreenGridFastMoments

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace V8.RealModel.ScreenGrid

/-- Binary powering with enough structural fuel agrees with the checked interval engine. -/
def powerRangeFuel (num den : ℕ) : ℕ → ℕ → IntRange
  | 0, _ => ⟨precision,precision⟩
  | fuel+1, n =>
    if n = 0 then ⟨precision,precision⟩ else
      let a := (powerRangeFuel num den fuel (n/2)).square
      if n%2 = 0 then a else a.ratio num den

theorem powerRangeFuel_eq (num den fuel n : ℕ) (hn : n < 2^fuel) :
    powerRangeFuel num den fuel n = powerRange num den n := by
  induction fuel generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    subst n
    rw [powerRange]
    rfl
  | succ fuel ih =>
    by_cases hn0 : n = 0
    · subst n
      rw [powerRange]
      rfl
    · have hHalf : n/2 < 2^fuel := by
        rw [pow_succ] at hn
        omega
      rw [powerRangeFuel,ite_eq_right hn0,ih _ hHalf]
      conv_rhs => rw [powerRange]
      rw [dite_eq_right hn0]

def forwardExcessFuel (fuel n k j num den : ℕ) : ℕ → IntRange × (ℕ × ℕ)
  | 0 => (powerRangeFuel (den-num) den fuel n,(0,0))
  | i+1 =>
    let p := forwardExcessFuel fuel n k j num den i
    let w := k^j-i^j
    (p.1.ratio ((n-i)*num) ((i+1)*(den-num)),(p.2.1+w*p.1.lower,p.2.2+w*p.1.upper))

theorem forwardExcessFuel_eq (fuel n k j num den i : ℕ) (hn : n < 2^fuel) :
    forwardExcessFuel fuel n k j num den i = forwardExcess n k j num den i := by
  induction i with
  | zero => simp only [forwardExcessFuel,forwardExcess,powerRangeFuel_eq _ _ _ _ hn]
  | succ i ih => simp only [forwardExcessFuel,forwardExcess,ih]

def fastCappRangeFuel (fuel n k j num den : ℕ) : MomentRange :=
  let e := (forwardExcessFuel fuel n k j num den k).2
  let target := (k^j*precision:ℕ)
  let lo := (target:ℤ)-e.2
  let hi := (target:ℤ)-e.1
  let divisor : ℤ := 10^76
  ⟨lo/divisor,-((-hi)/divisor)⟩

theorem fastCappRangeFuel_eq (fuel n k j num den : ℕ) (hn : n < 2^fuel) :
    fastCappRangeFuel fuel n k j num den = fastCappRange n k j num den := by
  simp only [fastCappRangeFuel,fastCappRange,forwardExcessFuel_eq _ _ _ _ _ _ _ hn]

def fastRoundedGridCellFuel (fuel n k i : ℕ) (row : CellEndpoint) : RoundedGridCell :=
  let u := cellMassNumerator i
  let v := cellMassNumerator (i+1)
  let d := cellMassDenominator n
  let Wa := fastCappRangeFuel fuel n k 1 u d
  let Wb := fastCappRangeFuel fuel n k 1 v d
  let Ta := fastCappRangeFuel fuel n k 2 u d
  let Tb := fastCappRangeFuel fuel n k 2 v d
  let Za := fastCappRangeFuel fuel (n-1) (k-1) 1 u d
  let Zb := fastCappRangeFuel fuel (n-1) (k-1) 1 v d
  ⟨row.lower,row.upper,v-u,Wb.lower-Wa.upper,Zb.upper-Za.lower,
    gridDenominator*(Tb.upper-Ta.lower)-2*u*(Zb.lower-Za.upper)⟩

theorem fastRoundedGridCellFuel_eq (fuel n k i : ℕ) (row : CellEndpoint) (hn : n < 2^fuel) :
    fastRoundedGridCellFuel fuel n k i row = fastRoundedGridCell n k i row := by
  have hm := (Nat.sub_le n 1).trans_lt hn
  simp only [fastRoundedGridCellFuel,fastRoundedGridCell,fastCappRangeFuel_eq _ _ _ _ _ _ hn,
    fastCappRangeFuel_eq _ _ _ _ _ _ hm]

def fastRoundedRowsFuel (fuel n k : ℕ) : ℕ → List CellEndpoint → List RoundedGridCell
  | _, [] => []
  | i, row::rows => fastRoundedGridCellFuel fuel n k i row::fastRoundedRowsFuel fuel n k (i+1) rows

theorem fastRoundedRowsFuel_eq (fuel n k i : ℕ) (rows : List CellEndpoint) (hn : n < 2^fuel) :
    fastRoundedRowsFuel fuel n k i rows = fastRoundedRows n k i rows := by
  induction rows generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [fastRoundedRowsFuel,fastRoundedRows,fastRoundedGridCellFuel_eq _ _ _ _ _ hn,ih]

end V8.RealModel.ScreenGrid
