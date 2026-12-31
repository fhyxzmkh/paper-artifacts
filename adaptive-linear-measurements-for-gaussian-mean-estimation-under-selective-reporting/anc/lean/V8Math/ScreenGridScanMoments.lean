import V8Math.ScreenGridFuelMoments

set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace V8.RealModel.ScreenGrid

def powerRange32 (num den n : ℕ) : IntRange :=
  if n < 2^32 then powerRangeFuel num den 32 n else powerRange num den n

theorem powerRange32_eq (num den n : ℕ) : powerRange32 num den n = powerRange num den n := by
  unfold powerRange32
  split_ifs with h
  · exact powerRangeFuel_eq num den 32 n h
  · rfl

structure ExcessMoments where
  mass : IntRange
  firstLo : ℕ
  firstHi : ℕ
  secondLo : ℕ
  secondHi : ℕ

def combinedExcess (n k num den : ℕ) : ℕ → ExcessMoments
  | 0 => ⟨powerRange32 (den-num) den n,0,0,0,0⟩
  | i+1 =>
    let s := combinedExcess n k num den i
    let w := k-i
    let t := k*k-i*i
    ⟨s.mass.ratio ((n-i)*num) ((i+1)*(den-num)),
      s.firstLo + w*s.mass.lower,s.firstHi + w*s.mass.upper,
      s.secondLo + t*s.mass.lower,s.secondHi + t*s.mass.upper⟩

theorem combinedExcess_correct (n k num den i : ℕ) :
    let a := combinedExcess n k num den i
    a.mass = massRange n num den i ∧
    (a.firstLo,a.firstHi) = excess n k 1 num den i ∧
    (a.secondLo,a.secondHi) = excess n k 2 num den i := by
  induction i with
  | zero => simp [combinedExcess,powerRange32_eq,massRange,excess]
  | succ i ih =>
    obtain ⟨hMass,hFirst,hSecond⟩ := ih
    have hF : (combinedExcess n k num den i).firstLo = (excess n k 1 num den i).1 ∧
        (combinedExcess n k num den i).firstHi = (excess n k 1 num den i).2 := Prod.mk.inj hFirst
    have hS : (combinedExcess n k num den i).secondLo = (excess n k 2 num den i).1 ∧
        (combinedExcess n k num den i).secondHi = (excess n k 2 num den i).2 := Prod.mk.inj hSecond
    simp only [combinedExcess,massRange,excess,hMass,hF.1,hF.2,hS.1,hS.2,pow_one,pow_two,
      and_self]

def fromExcess (target lo hi : ℕ) : MomentRange :=
  let d : ℤ := 10^76
  ⟨((target:ℤ)-hi)/d,-((-((target:ℤ)-lo))/d)⟩

structure PointMoments where
  first : MomentRange
  second : MomentRange
  shifted : MomentRange

def pointMoments (n k i : ℕ) : PointMoments :=
  let num := cellMassNumerator i
  let den := cellMassDenominator n
  let a := combinedExcess n k num den k
  let b := combinedExcess (n-1) (k-1) num den (k-1)
  ⟨fromExcess (k*precision) a.firstLo a.firstHi,
    fromExcess (k*k*precision) a.secondLo a.secondHi,
    fromExcess ((k-1)*precision) b.firstLo b.firstHi⟩

theorem pointMoments_correct (n k i : ℕ) :
    let a := pointMoments n k i
    let num := cellMassNumerator i
    let den := cellMassDenominator n
    a.first = cappRange n k 1 num den ∧ a.second = cappRange n k 2 num den ∧
    a.shifted = cappRange (n-1) (k-1) 1 num den := by
  let num := cellMassNumerator i
  let den := cellMassDenominator n
  obtain ⟨_,hF,hS⟩ := combinedExcess_correct n k num den k
  obtain ⟨_,hB,_⟩ := combinedExcess_correct (n-1) (k-1) num den (k-1)
  have hf₁ := congrArg Prod.fst hF
  have hf₂ := congrArg Prod.snd hF
  have hs₁ := congrArg Prod.fst hS
  have hs₂ := congrArg Prod.snd hS
  have hb₁ := congrArg Prod.fst hB
  have hb₂ := congrArg Prod.snd hB
  dsimp only [num,den] at hf₁ hf₂ hs₁ hs₂ hb₁ hb₂
  simp only [pointMoments,fromExcess,cappRange,hf₁,hf₂,hs₁,hs₂,hb₁,hb₂,pow_one,pow_two,
    and_self]

def cellFromPoints (i : ℕ) (row : CellEndpoint) (a b : PointMoments) : RoundedGridCell :=
  ⟨row.lower,row.upper,cellMassNumerator (i+1)-cellMassNumerator i,
    b.first.lower-a.first.upper,b.shifted.upper-a.shifted.lower,
    gridDenominator*(b.second.upper-a.second.lower)-2*cellMassNumerator i*(b.shifted.lower-a.shifted.upper)⟩

theorem cellFromPoints_eq (n k i : ℕ) (row : CellEndpoint) :
    cellFromPoints i row (pointMoments n k i) (pointMoments n k (i+1)) =
      fastRoundedGridCell n k i row := by
  obtain ⟨ha₁,ha₂,ha₃⟩ := pointMoments_correct n k i
  obtain ⟨hb₁,hb₂,hb₃⟩ := pointMoments_correct n k (i+1)
  simp only [cellFromPoints,fastRoundedGridCell_eq,roundedGridCell,ha₁,ha₂,ha₃,hb₁,hb₂,hb₃]

def scanPointMoments (n k : ℕ) : ℕ → PointMoments → List CellEndpoint → List RoundedGridCell
  | _,_,[] => []
  | i,a,row::rows =>
    let b := pointMoments n k (i+1)
    cellFromPoints i row a b::scanPointMoments n k (i+1) b rows

def scanRoundedRows (n k i : ℕ) (rows : List CellEndpoint) : List RoundedGridCell :=
  scanPointMoments n k i (pointMoments n k i) rows

theorem scanRoundedRows_eq (n k i : ℕ) (rows : List CellEndpoint) :
    scanRoundedRows n k i rows = fastRoundedRows n k i rows := by
  induction rows generalizing i with
  | nil => rfl
  | cons row rows ih =>
    change cellFromPoints i row (pointMoments n k i) (pointMoments n k (i+1))::
      scanRoundedRows n k (i+1) rows = fastRoundedGridCell n k i row::fastRoundedRows n k (i+1) rows
    rw [cellFromPoints_eq,ih]

end V8.RealModel.ScreenGrid

