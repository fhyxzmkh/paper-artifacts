import V8Math.ScreenBalancedTables
import V8Math.ScreenGridCheckedList

open scoped BigOperators
open V8.RealModel.QuadCheck
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace V8.RealModel
namespace QuadCheck

def Box.mulNonnegative (a b : Box) : Box :=
  if 0 ≤ a.lo ∧ a.lo ≤ a.hi ∧ 0 ≤ b.lo ∧ b.lo ≤ b.hi then
    (Box.mk (a.lo*b.lo) (a.hi*b.hi)).divNat S
  else a*b

theorem Box.mulNonnegative_eq (a b : Box) : a.mulNonnegative b = a*b := by
  unfold Box.mulNonnegative
  split_ifs with h
  · obtain ⟨ha,hA,hb,hB⟩ := h
    have ha' : 0 ≤ a.hi := ha.trans hA
    have hb' : 0 ≤ b.hi := hb.trans hB
    have h₀ := mul_le_mul_of_nonneg_left hB ha
    have h₁ := mul_le_mul_of_nonneg_right hA hb
    have h₂ := mul_le_mul_of_nonneg_right hA hb'
    have h₃ := mul_le_mul_of_nonneg_left hB ha'
    change (Box.mk (a.lo*b.lo) (a.hi*b.hi)).divNat S = (a.product b).divNat S
    rw [Box.product,min_eq_left h₀,min_eq_left h₃,min_eq_left h₁,
      max_eq_right h₀,max_eq_right h₃,max_eq_right h₂]
  · rfl

def nearbyMassHorner (a d : ℤ) : ℤ :=
  let u : ℤ := 10^12
  let a₂ := a*a
  let u₂ := u*u
  d*(1680*u₂*u+d*(-840*a*u₂+d*(280*(a₂*u-u₂)+d*(70*(3*a*u-a₂*a)+
    d*(42*(u-2*a₂)+d*(-35*a-5*d))))))

theorem nearbyMassHorner_eq (a d : ℤ) : nearbyMassHorner a d = nearbyMassNumerator a d := by
  unfold nearbyMassHorner nearbyMassNumerator
  ring

def rapidNearbyTail (Qnodes pdfNodes : ℤ → Box) (x : ℤ) : Box :=
  let a := nearbyAnchor x
  let d := nearbyOffset x
  let ratio := (frac (nearbyMassHorner a d) nearbyMassDenominator).widen (nearbyMassError d)
  Qnodes a - (pdfNodes a).mulNonnegative ratio

theorem rapidNearbyTail_eq (Qnodes pdfNodes : ℤ → Box) (x : ℤ) :
    rapidNearbyTail Qnodes pdfNodes x = nearbyTailBox Qnodes pdfNodes x := by
  simp only [rapidNearbyTail,nearbyTailBox,nearbyMassBox,nearbyMassHorner_eq,Box.mulNonnegative_eq]

end QuadCheck

namespace ScreenGrid

def rapidTailMicros (x : ℤ) : Box :=
  if 0 ≤ x ∧ x ≤ 9000000 then
    rapidNearbyTail (fun a => (balancedAnchor (a/10000).toNat).1)
      (fun a => (balancedAnchor (a/10000).toNat).2) x
  else fastTailMicros x

theorem rapidTailMicros_eq (x : ℤ) : rapidTailMicros x = balancedTailMicros x := by
  simp only [rapidTailMicros,balancedTailMicros,rapidNearbyTail_eq]

theorem rapidTailMicros_holds (x : ℤ) : (rapidTailMicros x).Holds (Q (micros x)) := by
  rw [rapidTailMicros_eq]
  exact balancedTailMicros_holds x

def gateFromTailUpper (q : ℤ) : ℕ := ((S:ℤ) - - (-(3*q)/2)).toNat

theorem partnerGateBy_eq_gateFromTailUpper (tail : ℤ → Box) (y : ℤ) (h : (tail y).lo ≤ (tail y).hi) :
    partnerGateBy tail y = gateFromTailUpper (tail y).hi := by
  let H : ℤ := 3*(S:ℤ)/2
  have hf₀ : (frac 3 2).lo = H := by decide +kernel
  have hf₁ : (frac 3 2).hi = H := by decide +kernel
  have hH : 0 ≤ H := by decide +kernel
  have hS : (0:ℤ) < S := by exact_mod_cast S_pos
  have hMul : H*2 = (S:ℤ)*3 := by decide +kernel
  have hM := mul_le_mul_of_nonneg_left h hH
  change ((S:ℤ) - ((frac 3 2 * tail y).hi)).toNat = _
  have hh : (frac 3 2 * tail y).hi = - (-(H*(tail y).hi)/(S:ℤ)) := by
    change -(-((frac 3 2).product (tail y)).hi/(S:ℤ)) = _
    simp only [Box.product,hf₀,hf₁,max_eq_right hM,max_self]
  have he : -(H*(tail y).hi)/(S:ℤ) = -(3*(tail y).hi)/2 := by
    let x := (tail y).hi
    have h2 : 0 < (2:ℤ) := by decide
    change -(H*x)/(S:ℤ) = -(3*x)/2
    calc
      _ = (-(H*x)*2)/((S:ℤ)*2) := (Int.mul_ediv_mul_of_pos_left _ _ h2).symm
      _ = (-(3*x)*(S:ℤ))/(2*(S:ℤ)) := by
        have hn : -(H*x)*2 = -(3*x)*(S:ℤ) := by
          calc
            _ = -(H*2)*x := by ring
            _ = _ := by rw [hMul]; ring
        rw [hn,mul_comm (S:ℤ) 2]
      _ = _ := Int.mul_ediv_mul_of_pos_left _ _ hS
  rw [hh,he,gateFromTailUpper]

def scanPairTerms (tail : ℤ → Box) (nodes : ℕ → ℕ) (y c : ℤ) :
    ℕ → Box → ℕ → ℕ
  | _,_,0 => 0
  | i,a,left+1 =>
    let b := pairTailBy tail y (i+1)
    let w := (a.lo-b.hi).toNat
    let gate := gateFromTailUpper (tail (y+screenOffset i-c)).hi
    w*indexedGainChord nodes gate S + scanPairTerms tail nodes y c (i+1) b left

def scanPairSurvival (tail : ℤ → Box) (nodes : ℕ → ℕ) (y c : ℤ) : ℕ :=
  scanPairTerms tail nodes y c 0 (pairTailBy tail y 0) 6

theorem scanPairSurvival_eq (tail : ℤ → Box) (nodes : ℕ → ℕ) (y c : ℤ)
    (h : ∀ x, (tail x).lo ≤ (tail x).hi) :
    scanPairSurvival tail nodes y c = pairSurvivalLowerBy tail nodes y c := by
  simp only [scanPairSurvival,scanPairTerms,pairSurvivalLowerBy,Finset.sum_range_succ,
    Finset.sum_range_zero,pairTailWidthBy,Nat.zero_add,Nat.add_zero]
  simp only [Nat.reduceAdd,partnerGateBy_eq_gateFromTailUpper _ _ (h _)]
  ac_rfl

def CellEndpoint.scanCheck (tail : ℤ → Box) (nodes : ℕ → ℕ)
    (n r cap c i : ℕ) (row : CellEndpoint) : Bool :=
  decide (2000000 ≤ row.lower) && decide (row.lower ≤ row.upper) && decide (row.upper ≤ 8000000) &&
    decide (c ≤ row.lower) &&
    decide (cellMassNumerator (i+1)*(S*gainScale) ≤
      scanPairSurvival tail nodes row.lower c*cellMassDenominator n) &&
    (if i=0 then decide (row.upper=8000000) else
      decide (3*cap*(tail row.upper).hi*cellMassDenominator n ≤ cellMassNumerator i*r*S))

theorem CellEndpoint.scanCheck_eq (tail : ℤ → Box) (nodes : ℕ → ℕ)
    (n r cap c i : ℕ) (row : CellEndpoint) (h : ∀ x, (tail x).lo ≤ (tail x).hi) :
    row.scanCheck tail nodes n r cap c i = row.checkBy tail nodes n r cap c i := by
  simp only [CellEndpoint.scanCheck,CellEndpoint.checkBy,scanPairSurvival_eq _ _ _ _ h]

def scanCheckCells (tail : ℤ → Box) (nodes : ℕ → ℕ) (n r cap c : ℕ) :
    ℕ → List CellEndpoint → Bool
  | _,[] => true
  | i,row::rows => row.scanCheck tail nodes n r cap c i && scanCheckCells tail nodes n r cap c (i+1) rows

theorem scanCheckCells_eq (tail : ℤ → Box) (nodes : ℕ → ℕ) (n r cap c i : ℕ) (rows : List CellEndpoint)
    (h : ∀ x, (tail x).lo ≤ (tail x).hi) :
    scanCheckCells tail nodes n r cap c i rows = checkCells tail nodes n r cap c i rows := by
  induction rows generalizing i with
  | nil => rfl
  | cons x a ih => simp only [scanCheckCells,checkCells,CellEndpoint.scanCheck_eq _ _ _ _ _ _ _ _ h,ih]

theorem scanCheckCells_rapid_eq_balanced (nodes : ℕ → ℕ) (n r cap c i : ℕ)
    (rows : List CellEndpoint) :
    scanCheckCells rapidTailMicros nodes n r cap c i rows =
      checkCells balancedTailMicros nodes n r cap c i rows := by
  have h (x : ℤ) : (rapidTailMicros x).lo ≤ (rapidTailMicros x).hi := by
    obtain ⟨h₀,h₁⟩ := rapidTailMicros_holds x
    exact_mod_cast h₀.trans h₁
  rw [scanCheckCells_eq _ _ _ _ _ _ _ _ h,funext rapidTailMicros_eq]
end ScreenGrid
end V8.RealModel

