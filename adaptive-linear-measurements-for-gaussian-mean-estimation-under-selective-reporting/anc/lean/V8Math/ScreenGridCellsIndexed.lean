import V8Math.ScreenGridCellsFast

open Set
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000
namespace V8.RealModel.ScreenGrid

def indexedGainChord (nodes : ℕ → ℕ) (num den : ℕ) : ℕ :=
  let i := 1000*num/den
  let j := 1000*num%den
  if i = 1000 then nodes i else (nodes i*(den-j)+nodes (i+1)*j)/den

theorem indexedGainChord_eq {nodes : ℕ → ℕ} {r cap num den : ℕ}
    (h : ∀ i ≤ 1000, nodes i = gainNode r cap i) (hd : 0 < den) (hn : num ≤ den) :
    indexedGainChord nodes num den = gainChord r cap num den := by
  let i := 1000*num/den
  let j := 1000*num%den
  have hi : i ≤ 1000 := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd).2
    ((Nat.mul_le_mul_left 1000 hn).trans_lt (Nat.mul_lt_mul_of_pos_right (by decide) hd)))
  change (if i=1000 then nodes i else (nodes i*(den-j)+nodes (i+1)*j)/den) =
    (if i=1000 then gainNode r cap i else (gainNode r cap i*(den-j)+gainNode r cap (i+1)*j)/den)
  split_ifs with he
  · exact h i hi
  · rw [h i hi,h (i+1) (Nat.succ_le_of_lt (lt_of_le_of_ne hi he))]

def indexedPairSurvivalLower (nodes : ℕ → ℕ) (y c : ℤ) : ℕ :=
  ∑ j ∈ Finset.range 6, fastTailWidth y j * indexedGainChord nodes (fastGateLowerNumerator (y+screenOffset j-c)) QuadCheck.S

theorem indexedPairSurvivalLower_eq {nodes : ℕ → ℕ} {r cap : ℕ} {y c : ℤ}
    (h : ∀ i ≤ 1000, nodes i = gainNode r cap i)
    (hy : ∀ j ∈ Finset.range 6, 0 ≤ y+screenOffset j-c) :
    indexedPairSurvivalLower nodes y c = fastPairSurvivalLower r cap y c := by
  unfold indexedPairSurvivalLower fastPairSurvivalLower
  exact Finset.sum_congr rfl fun j hj => congrArg (fastTailWidth y j * ·)
    (indexedGainChord_eq h QuadCheck.S_pos (fastGateLower_le_scale (hy j hj)))

def CellEndpoint.IndexedCertified (nodes : ℕ → ℕ) (n r cap c i : ℕ) (row : CellEndpoint) : Prop :=
  2000000 ≤ row.lower ∧ row.lower ≤ row.upper ∧ row.upper ≤ 8000000 ∧ c ≤ row.lower ∧
    cellMassNumerator (i+1)*(QuadCheck.S*gainScale) ≤
      indexedPairSurvivalLower nodes row.lower c*cellMassDenominator n ∧
    (if i=0 then row.upper=8000000 else
      3*cap*(fastTailMicros row.upper).hi*cellMassDenominator n ≤ cellMassNumerator i*r*QuadCheck.S)

instance CellEndpoint.indexedCertifiedDecidable (nodes : ℕ → ℕ) (n r cap c i : ℕ) (row : CellEndpoint) :
    Decidable (row.IndexedCertified nodes n r cap c i) := by
  unfold CellEndpoint.IndexedCertified
  infer_instance

theorem CellEndpoint.indexedCertified_fast {nodes : ℕ → ℕ} {n r cap c i : ℕ} {row : CellEndpoint}
    (h : ∀ i ≤ 1000, nodes i = gainNode r cap i)
    (hc : row.IndexedCertified nodes n r cap c i) : row.CertifiedFast n r cap c i := by
  have hArg (j : ℕ) (_ : j ∈ Finset.range 6) : 0 ≤ (row.lower:ℤ)+screenOffset j-c := by
    have hOff : 0 ≤ screenOffset j := (monotone_nat_of_le_succ screenOffset_next) (Nat.zero_le _)
    have hC : (c:ℤ) ≤ row.lower := by exact_mod_cast hc.2.2.2.1
    omega
  unfold CellEndpoint.IndexedCertified at hc
  rw [indexedPairSurvivalLower_eq h hArg] at hc
  exact hc

end V8.RealModel.ScreenGrid