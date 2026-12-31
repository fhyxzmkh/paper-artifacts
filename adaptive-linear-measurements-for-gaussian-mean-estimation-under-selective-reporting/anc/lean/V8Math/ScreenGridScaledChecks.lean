import V8Math.ScreenGridTailScale

open V8.RealModel.QuadCheck
set_option autoImplicit false
namespace V8.RealModel.ScreenGrid

private def halfTailInflation : ℕ := 5*10^69

private theorem halfTailInflation_pos : 0 < halfTailInflation := by decide +kernel
private theorem inflation_is_double : tailInflation = 2*halfTailInflation := by decide +kernel
private theorem scale_inflates_gate : halfTailInflation*(2*smallTailScale) = S := by decide +kernel
private theorem toNat_mul_scale (m : ℕ) (t : ℤ) :
    ((m:ℤ)*t).toNat = m*t.toNat := by
  by_cases ht : 0 ≤ t
  · rw [Int.toNat_mul (by positivity) ht,Int.toNat_natCast]
  · have hp : (m:ℤ)*t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge ht)
    rw [Int.toNat_eq_zero.mpr hp,Int.toNat_eq_zero.mpr (le_of_not_ge ht),Nat.mul_zero]

def smallGateUpper (q : ℤ) : ℕ := (((2*smallTailScale:ℕ):ℤ)-3*q).toNat

private theorem gate_inflate (q : ℤ) :
    gateFromTailUpper ((tailInflation:ℤ)*q) = halfTailInflation*smallGateUpper q := by
  have hs : (S:ℤ) = (halfTailInflation:ℤ)*((2*smallTailScale:ℕ):ℤ) := by
    exact_mod_cast scale_inflates_gate.symm
  have hm : -(3*((tailInflation:ℤ)*q)) = (-((halfTailInflation:ℤ)*(3*q)))*2 := by
    rw [inflation_is_double]
    push_cast
    ring
  unfold gateFromTailUpper smallGateUpper
  rw [hs,hm,Int.mul_ediv_cancel _ (by decide : (2:ℤ) ≠ 0),neg_neg,← mul_sub,toNat_mul_scale]

private theorem indexedGainChord_scale (nodes : ℕ → ℕ) (m num den : ℕ) (hm : 0 < m) :
    indexedGainChord nodes (m*num) (m*den) = indexedGainChord nodes num den := by
  let q := 1000*num/den
  let r := 1000*num%den
  have h : 1000*(m*num) = m*(1000*num) := by ring
  simp only [indexedGainChord,h,Nat.mul_div_mul_left _ _ hm,Nat.mul_mod_mul_left]
  split_ifs
  · rfl
  · change (nodes q*(m*den-m*r)+nodes (q+1)*(m*r))/(m*den) = _
    rw [← Nat.mul_sub_left_distrib]
    have he : nodes q*(m*(den-r))+nodes (q+1)*(m*r) =
        m*(nodes q*(den-r)+nodes (q+1)*r) := by ring
    rw [he,Nat.mul_div_mul_left _ _ hm]

private theorem pairTailBy_inflate (tail : ℤ → Box) (y : ℤ) (j : ℕ) :
    pairTailBy (inflateTail tail) y j = inflateTailBox (pairTailBy tail y j) := by
  unfold pairTailBy
  split_ifs
  · rfl
  · change (0:Box) = ⟨(tailInflation:ℤ)*0,(tailInflation:ℤ)*0⟩
    simp only [mul_zero]
    rfl

private theorem tailWidth_inflate (a b : Box) :
    ((inflateTailBox a).lo-(inflateTailBox b).hi).toNat = tailInflation*(a.lo-b.hi).toNat := by
  change ((tailInflation:ℤ)*a.lo-(tailInflation:ℤ)*b.hi).toNat =
    tailInflation*(a.lo-b.hi).toNat
  rw [← mul_sub,toNat_mul_scale]

def smallPairTerms (tail : ℤ → Box) (nodes : ℕ → ℕ) (y c : ℤ) :
    ℕ → Box → ℕ → ℕ
  | _,_,0 => 0
  | i,a,left+1 =>
    let b := pairTailBy tail y (i+1)
    let w := (a.lo-b.hi).toNat
    let gate := smallGateUpper (tail (y+screenOffset i-c)).hi
    w*indexedGainChord nodes gate (2*smallTailScale)+smallPairTerms tail nodes y c (i+1) b left

private theorem scanPairTerms_inflate (tail : ℤ → Box) (nodes : ℕ → ℕ) (y c : ℤ)
    (i : ℕ) (a : Box) (remaining : ℕ) :
    scanPairTerms (inflateTail tail) nodes y c i (inflateTailBox a) remaining =
      tailInflation*smallPairTerms tail nodes y c i a remaining := by
  induction remaining generalizing i a with
  | zero => simp [scanPairTerms,smallPairTerms]
  | succ remaining ih =>
    simp only [scanPairTerms,smallPairTerms,pairTailBy_inflate,tailWidth_inflate,ih]
    rw [show ((inflateTail tail) (y+screenOffset i-c)).hi =
      (tailInflation:ℤ)*(tail (y+screenOffset i-c)).hi from rfl,gate_inflate]
    rw [← scale_inflates_gate,indexedGainChord_scale _ _ _ _ halfTailInflation_pos]
    ring

def smallPairSurvival (tail : ℤ → Box) (nodes : ℕ → ℕ) (y c : ℤ) : ℕ :=
  smallPairTerms tail nodes y c 0 (pairTailBy tail y 0) 6

private theorem scanPairSurvival_inflate (tail : ℤ → Box) (nodes : ℕ → ℕ) (y c : ℤ) :
    scanPairSurvival (inflateTail tail) nodes y c = tailInflation*smallPairSurvival tail nodes y c := by
  rw [scanPairSurvival,smallPairSurvival,pairTailBy_inflate,scanPairTerms_inflate]

def CellEndpoint.checkSmall (tail : ℤ → Box) (nodes : ℕ → ℕ)
    (n r cap c i : ℕ) (row : CellEndpoint) : Bool :=
  decide (2000000 ≤ row.lower) && decide (row.lower ≤ row.upper) && decide (row.upper ≤ 8000000) &&
    decide (c ≤ row.lower) &&
    decide (cellMassNumerator (i+1)*(smallTailScale*gainScale) ≤
      smallPairSurvival tail nodes row.lower c*cellMassDenominator n) &&
    (if i=0 then decide (row.upper=8000000) else
      decide (3*cap*(tail row.upper).hi*cellMassDenominator n ≤ cellMassNumerator i*r*smallTailScale))

private theorem CellEndpoint.checkSmall_eq_scan (tail : ℤ → Box) (nodes : ℕ → ℕ)
    (n r cap c i : ℕ) (row : CellEndpoint) :
    row.checkSmall tail nodes n r cap c i = row.scanCheck (inflateTail tail) nodes n r cap c i := by
  let L := cellMassNumerator (i+1)*(smallTailScale*gainScale)
  let R := smallPairSurvival tail nodes row.lower c*cellMassDenominator n
  let U : ℤ := 3*cap*(tail row.upper).hi*cellMassDenominator n
  let V : ℤ := cellMassNumerator i*r*smallTailScale
  have hL : cellMassNumerator (i+1)*(S*gainScale) = tailInflation*L := by
    rw [← scale_inflates]
    dsimp only [L]
    ring
  have hR : scanPairSurvival (inflateTail tail) nodes row.lower c*cellMassDenominator n =
      tailInflation*R := by
    rw [scanPairSurvival_inflate]
    dsimp only [R]
    ring
  have hU : 3*cap*((inflateTail tail) row.upper).hi*cellMassDenominator n =
      (tailInflation:ℤ)*U := by
    dsimp only [U,inflateTail,inflateTailBox]
    ring
  have hV : (cellMassNumerator i*r*S:ℤ) = (tailInflation:ℤ)*V := by
    rw [← scale_inflates]
    dsimp only [V]
    push_cast
    ring
  have hNat : decide (tailInflation*L ≤ tailInflation*R) = decide (L ≤ R) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Nat.mul_le_mul_left_iff tailInflation_pos]
  have hInt : decide ((tailInflation:ℤ)*U ≤ (tailInflation:ℤ)*V) = decide (U ≤ V) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,mul_le_mul_iff_of_pos_left
      (show (0:ℤ) < tailInflation by exact_mod_cast tailInflation_pos)]
  unfold CellEndpoint.checkSmall CellEndpoint.scanCheck
  rw [hL,hR,hU,hV,hNat,hInt]

def checkSmallCells (tail : ℤ → Box) (nodes : ℕ → ℕ) (n r cap c : ℕ) :
    ℕ → List CellEndpoint → Bool
  | _,[] => true
  | i,row::rows => row.checkSmall tail nodes n r cap c i && checkSmallCells tail nodes n r cap c (i+1) rows

theorem checkSmallCells_eq (tail : ℤ → Box) (nodes : ℕ → ℕ) (n r cap c i : ℕ)
    (rows : List CellEndpoint) (h : ∀ x, (inflateTail tail x).lo ≤ (inflateTail tail x).hi) :
    checkSmallCells tail nodes n r cap c i rows =
      checkCells (inflateTail tail) nodes n r cap c i rows := by
  rw [← scanCheckCells_eq _ _ _ _ _ _ _ _ h]
  induction rows generalizing i with
  | nil => rfl
  | cons x xs ih => simp only [checkSmallCells,scanCheckCells,CellEndpoint.checkSmall_eq_scan,ih]

end V8.RealModel.ScreenGrid


#print axioms V8.RealModel.ScreenGrid.checkSmallCells_eq
