import V8Math.ScreenGridScanMoments

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace V8.RealModel.ScreenGrid

private def wholePower : IntRange := ⟨precision,precision⟩

private theorem wholePower_square : wholePower.square = wholePower := by decide +kernel

private theorem zeroPowerFuel (num den fuel : ℕ) :
    powerRangeFuel num den fuel 0 = wholePower := by
  cases fuel <;> simp [powerRangeFuel,wholePower]

/-- Directed interval powers at consecutive exponents, with shared binary work. -/
def powersWithPredecessor (num den : ℕ) : ℕ → ℕ → IntRange × IntRange
  | 0,_ => (wholePower,wholePower)
  | fuel+1,n =>
    if n = 0 then (wholePower,wholePower)
    else if n%2 = 0 then
      let p := powersWithPredecessor num den fuel (n/2)
      (p.1.square,p.2.square.ratio num den)
    else
      let p := (powerRangeFuel num den fuel (n/2)).square
      (p.ratio num den,p)

theorem powersWithPredecessor_eq (num den fuel n : ℕ) :
    powersWithPredecessor num den fuel n =
      (powerRangeFuel num den fuel n,powerRangeFuel num den fuel (n-1)) := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
    by_cases h0 : n=0
    · subst n
      simp only [powersWithPredecessor,ite_true,Nat.zero_sub,zeroPowerFuel]
    by_cases h1 : n=1
    · subst n
      have hz : (1:ℕ)/2=0 := by decide
      have hm : (1:ℕ)%2 ≠ 0 := by decide
      simp only [powersWithPredecessor,powerRangeFuel,one_ne_zero,
        ite_eq_right hm,ite_false,ite_true,hz,Nat.sub_self,zeroPowerFuel,wholePower_square]
      rfl
    have hp : n-1 ≠ 0 := by omega
    by_cases hmod : n%2=0
    · have hh : (n-1)/2 = n/2-1 := by omega
      have hm : (n-1)%2 ≠ 0 := by omega
      simp only [powersWithPredecessor,powerRangeFuel,ite_eq_right h0,ite_eq_right hp,
        ite_eq_left hmod,ite_eq_right hm,hh,ih]
    · have hh : (n-1)/2 = n/2 := by omega
      have hm : (n-1)%2 = 0 := by omega
      simp only [powersWithPredecessor,powerRangeFuel,ite_eq_right h0,ite_eq_right hp,
        ite_eq_right hmod,ite_eq_left hm,hh]

private def adjacentPower32 (num den n : ℕ) : IntRange × IntRange :=
  if n < 2^32 then powersWithPredecessor num den 32 n
  else (powerRange32 num den n,powerRange32 num den (n-1))

private theorem adjacentPower32_eq (num den n : ℕ) :
    adjacentPower32 num den n = (powerRange32 num den n,powerRange32 num den (n-1)) := by
  unfold adjacentPower32
  split_ifs with hn
  · simp only [powersWithPredecessor_eq,powerRange32,ite_eq_left hn,
      ite_eq_left ((Nat.sub_le n 1).trans_lt hn)]
  · rfl

private def combinedExcessFrom (mass : IntRange) (n k num den : ℕ) : ℕ → ExcessMoments
  | 0 => ⟨mass,0,0,0,0⟩
  | i+1 =>
    let s := combinedExcessFrom mass n k num den i
    let w := k-i
    let t := k*k-i*i
    ⟨s.mass.ratio ((n-i)*num) ((i+1)*(den-num)),
      s.firstLo+w*s.mass.lower,s.firstHi+w*s.mass.upper,
      s.secondLo+t*s.mass.lower,s.secondHi+t*s.mass.upper⟩

private theorem combinedExcessFrom_eq (n k num den i : ℕ) :
    combinedExcessFrom (powerRange32 (den-num) den n) n k num den i =
      combinedExcess n k num den i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [combinedExcessFrom,combinedExcess,ih]

def adjacentPointMoments (n k i : ℕ) : PointMoments :=
  let num := cellMassNumerator i
  let den := cellMassDenominator n
  let seeds := adjacentPower32 (den-num) den n
  let a := combinedExcessFrom seeds.1 n k num den k
  let b := combinedExcessFrom seeds.2 (n-1) (k-1) num den (k-1)
  ⟨fromExcess (k*precision) a.firstLo a.firstHi,
    fromExcess (k*k*precision) a.secondLo a.secondHi,
    fromExcess ((k-1)*precision) b.firstLo b.firstHi⟩

theorem adjacentPointMoments_eq (n k i : ℕ) :
    adjacentPointMoments n k i = pointMoments n k i := by
  simp only [adjacentPointMoments,pointMoments,adjacentPower32_eq,combinedExcessFrom_eq]

private def scanAdjacentMoments (n k : ℕ) : ℕ → PointMoments → List CellEndpoint → List RoundedGridCell
  | _,_,[] => []
  | i,a,row::rows =>
    let b := adjacentPointMoments n k (i+1)
    cellFromPoints i row a b::scanAdjacentMoments n k (i+1) b rows

private theorem scanAdjacentMoments_eq (n k i : ℕ) (a : PointMoments) (rows : List CellEndpoint) :
    scanAdjacentMoments n k i a rows = scanPointMoments n k i a rows := by
  induction rows generalizing i a with
  | nil => rfl
  | cons row rows ih =>
    simp only [scanAdjacentMoments,scanPointMoments,adjacentPointMoments_eq,ih]

def scanAdjacentRows (n k i : ℕ) (rows : List CellEndpoint) : List RoundedGridCell :=
  scanAdjacentMoments n k i (adjacentPointMoments n k i) rows

theorem scanAdjacentRows_eq (n k i : ℕ) (rows : List CellEndpoint) :
    scanAdjacentRows n k i rows = scanRoundedRows n k i rows := by
  simp only [scanAdjacentRows,scanRoundedRows,scanAdjacentMoments_eq,adjacentPointMoments_eq]

end V8.RealModel.ScreenGrid

#print axioms V8.RealModel.ScreenGrid.scanAdjacentRows_eq
