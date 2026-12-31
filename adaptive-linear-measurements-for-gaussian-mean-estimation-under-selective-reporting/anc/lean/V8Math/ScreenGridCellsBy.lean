import V8Math.ScreenNearbyTailBox
import V8Math.ScreenGridCellsIndexed

open Set
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace V8.RealModel.ScreenGrid
open QuadCheck

def pairTailBy (tail : ℤ → Box) (y : ℤ) (j : ℕ) : Box :=
  if j < 6 then tail (y+screenOffset j) else 0

theorem pairTailBy_holds {tail : ℤ → Box} (ht : ∀ x, (tail x).Holds (Q (micros x))) (y : ℤ) (j : ℕ) :
    (pairTailBy tail y j).Holds (boundedTail y j) := by
  unfold pairTailBy boundedTail
  split_ifs
  · exact ht _
  · exact whole_holds 0

private theorem tailGrid_monotone (y : ℤ) (j : ℕ) : boundedTail y (j+1) ≤ boundedTail y j := by
  unfold boundedTail
  split_ifs with ha hb hb
  · apply Q_anti.antitone
    unfold micros
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast Int.add_le_add_left (screenOffset_next j) y
  · omega
  · exact (Q_pos _).le
  · exact le_rfl

private theorem box_nat_lower {a : Box} {x : ℝ} (h : a.Holds x) (hx : 0 ≤ x) :
    (a.lo.toNat:ℝ) ≤ x*S := by
  by_cases ha : 0 ≤ a.lo
  · have he : ((a.lo.toNat:ℕ):ℤ) = a.lo := Int.toNat_of_nonneg ha
    exact (show (a.lo.toNat:ℝ)=(a.lo:ℝ) by exact_mod_cast he).trans_le h.1
  · rw [Int.toNat_eq_zero.mpr (le_of_not_ge ha),Nat.cast_zero]
    exact mul_nonneg hx grid_pos.le

def pairTailWidthBy (tail : ℤ → Box) (y : ℤ) (j : ℕ) : ℕ :=
  ((pairTailBy tail y j-pairTailBy tail y (j+1)).lo).toNat

theorem pairTailWidthBy_le {tail : ℤ → Box} (ht : ∀ x, (tail x).Holds (Q (micros x)))
    (y : ℤ) (j : ℕ) :
    (pairTailWidthBy tail y j:ℝ)/S ≤ boundedTail y j-boundedTail y (j+1) :=
  (div_le_iff₀ grid_pos).2 (box_nat_lower
    ((pairTailBy_holds ht y j).sub (pairTailBy_holds ht y (j+1))) (sub_nonneg.mpr (tailGrid_monotone y j)))

def partnerGateBy (tail : ℤ → Box) (y : ℤ) : ℕ := ((1:Box)-frac 3 2*tail y).lo.toNat

theorem partnerGateBy_holds {tail : ℤ → Box} (ht : ∀ x, (tail x).Holds (Q (micros x)))
    {y : ℤ} (hy : 0 ≤ y) :
    let p := 1-(3:ℝ)/2*Q (micros y)
    p ∈ Icc 0 1 ∧ (partnerGateBy tail y:ℝ)/S ≤ p := by
  have hQ : Q (micros y) ≤ 1/2 := (Q_anti.antitone (by unfold micros; positivity)).trans_eq rampQ_zero
  have hr : 1-(3:ℝ)/2*Q (micros y) ∈ Icc 0 1 :=
    ⟨by linarith only [hQ],by linarith only [Q_pos (micros y)]⟩
  exact ⟨hr,(div_le_iff₀ grid_pos).2
    (box_nat_lower ((whole_holds 1).sub ((frac_holds 3 (by decide : 0 < 2)).mul (ht y))) hr.1)⟩

def pairSurvivalLowerBy (tail : ℤ → Box) (nodes : ℕ → ℕ) (y c : ℤ) : ℕ :=
  ∑ j ∈ Finset.range 6,
    pairTailWidthBy tail y j * indexedGainChord nodes (partnerGateBy tail (y+screenOffset j-c)) S

theorem pairSurvivalLowerBy_le {tail : ℤ → Box} (ht : ∀ x, (tail x).Holds (Q (micros x)))
    {nodes : ℕ → ℕ} {r cap : ℕ} (hr : 0 < r) (hn : ∀ i ≤ 1000, nodes i = gainNode r cap i)
    {y c : ℤ} (hy : ∀ j ∈ Finset.range 6, 0 ≤ y+screenOffset j-c) :
    (pairSurvivalLowerBy tail nodes y c:ℝ)/((S:ℝ)*gainScale) ≤ pairSurvivalExpr r cap y c := by
  rw [pairSurvivalLowerBy,pairSurvivalExpr,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro j hj
  let z := y+screenOffset j-c
  obtain ⟨hP,hP'⟩ := partnerGateBy_holds ht (hy j hj)
  have hPG : (partnerGateBy tail z:ℝ)/S ∈ Icc 0 1 := ⟨by positivity,hP'.trans hP.2⟩
  have hN : partnerGateBy tail z ≤ S := by exact_mod_cast (div_le_one grid_pos).1 hPG.2
  rw [Nat.cast_mul,← div_mul_div_comm,indexedGainChord_eq hn S_pos hN]
  apply mul_le_mul (pairTailWidthBy_le ht y j) ?_ (by positivity) (sub_nonneg.mpr (tailGrid_monotone y j))
  exact (gainChord_lower hr S_pos hN).trans (gain_monotone r ((cap:ℝ)/r) hPG hP hP')

def CellEndpoint.CertifiedBy (tail : ℤ → Box) (nodes : ℕ → ℕ)
    (n r cap c i : ℕ) (row : CellEndpoint) : Prop :=
  2000000 ≤ row.lower ∧ row.lower ≤ row.upper ∧ row.upper ≤ 8000000 ∧ c ≤ row.lower ∧
    cellMassNumerator (i+1)*(S*gainScale) ≤ pairSurvivalLowerBy tail nodes row.lower c*cellMassDenominator n ∧
    (if i=0 then row.upper=8000000 else
      3*cap*(tail row.upper).hi*cellMassDenominator n ≤ cellMassNumerator i*r*S)

instance CellEndpoint.certifiedByDecidable (tail : ℤ → Box) (nodes : ℕ → ℕ)
    (n r cap c i : ℕ) (row : CellEndpoint) :
    Decidable (row.CertifiedBy tail nodes n r cap c i) := by unfold CellEndpoint.CertifiedBy; infer_instance

theorem CellEndpoint.certifiedBy_lower {tail : ℤ → Box} (ht : ∀ x, (tail x).Holds (Q (micros x)))
    {nodes : ℕ → ℕ} {n r cap c i : ℕ} {row : CellEndpoint}
    (hr : 0 < r) (hn : 0 < n) (hNode : ∀ j ≤ 1000, nodes j = gainNode r cap j)
    (h : row.CertifiedBy tail nodes n r cap c i) :
    (cellMassNumerator (i+1):ℝ)/cellMassDenominator n ≤ pairSurvivalExpr r cap row.lower c := by
  have hden : 0 < (cellMassDenominator n:ℝ) :=
    by exact_mod_cast (show 0 < cellMassDenominator n from Nat.mul_pos hn (by decide))
  have hscale : 0 < (S:ℝ)*gainScale := mul_pos grid_pos (by exact_mod_cast (show 0 < gainScale by decide))
  have hg (j : ℕ) (_ : j ∈ Finset.range 6) : 0 ≤ (row.lower:ℤ)+screenOffset j-c := by
    have hOff : 0 ≤ screenOffset j := (monotone_nat_of_le_succ screenOffset_next) (Nat.zero_le _)
    have hC : (c:ℤ) ≤ row.lower := by exact_mod_cast h.2.2.2.1
    omega
  refine (_root_.le_trans ?_ (pairSurvivalLowerBy_le ht hr hNode hg))
  apply (div_le_div_iff₀ hden hscale).2
  exact_mod_cast h.2.2.2.2.1

theorem CellEndpoint.certifiedBy_upper {tail : ℤ → Box} (ht : ∀ x, (tail x).Holds (Q (micros x)))
    {nodes : ℕ → ℕ} {n r cap c i : ℕ} {row : CellEndpoint}
    (hr : 0 < r) (hn : 0 < n) (hi : 0 < i) (h : row.CertifiedBy tail nodes n r cap c i) :
    3*(cap:ℝ)/r*Q (micros row.upper) ≤ (cellMassNumerator i:ℝ)/cellMassDenominator n := by
  let q := (tail row.upper).hi
  have hz : 3*cap*q*(cellMassDenominator n:ℤ) ≤ cellMassNumerator i*r*S := by
    simpa only [ite_eq_right hi.ne'] using h.2.2.2.2.2
  have hq : Q (micros row.upper) ≤ (q:ℝ)/S := (le_div_iff₀ grid_pos).2 (ht row.upper).2
  have hd : 0 < (cellMassDenominator n:ℝ) := by
    exact_mod_cast (show 0 < cellMassDenominator n from Nat.mul_pos hn (by decide))
  have hPos : 0 < (r:ℝ)*S := mul_pos (by exact_mod_cast hr) grid_pos
  have hR : 3*(cap:ℝ)*(q:ℝ)*(cellMassDenominator n:ℝ) ≤ (cellMassNumerator i:ℝ)*r*S := by exact_mod_cast hz
  refine (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 3*(cap:ℝ)/r)).trans ?_
  rw [div_mul_div_comm,div_le_div_iff₀ hPos hd,← mul_assoc]
  exact hR

end V8.RealModel.ScreenGrid