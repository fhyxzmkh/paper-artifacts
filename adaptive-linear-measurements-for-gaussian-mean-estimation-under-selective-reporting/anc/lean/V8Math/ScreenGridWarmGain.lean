import V8Math.ScreenGridGroupedQuantiles
import Batteries.Tactic.OpenPrivate

open V8.RealModel.QuadCheck
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace V8.RealModel.ScreenGrid

open private GroupTails groupTails groupedPairAt groupedTailAt anchorShift groupedPairTerms
  groupedPairSurvival CellEndpoint.checkGrouped from V8Math.ScreenGridGroupedQuantiles

private def chordScale : ℕ := 2*smallTailScale

/-- Integer data for one gain chord. The verifier checks every field against the exact gain table. -/
structure GainChordCache where
  index : ℕ
  left : ℕ
  right : ℕ
  base : ℕ
  slope : ℕ

abbrev GainChordCache.Valid (p : GainChordCache) (nodes : ℕ → ℕ) : Prop :=
  p.index ≠ 1000 ∧ p.left = p.index*chordScale ∧ p.right = (p.index+1)*chordScale ∧
  p.base = nodes p.index ∧ p.slope = nodes (p.index+1)-nodes p.index ∧
  nodes p.index ≤ nodes (p.index+1)

private def GainChordCache.value (p : GainChordCache) (x : ℕ) : ℕ :=
  p.base+p.slope*(x-p.left)/chordScale

private theorem GainChordCache.value_eq {p : GainChordCache} {nodes : ℕ → ℕ}
    {num : ℕ} (h : p.Valid nodes) (hl : p.left ≤ 1000*num) (hu : 1000*num < p.right) :
    p.value (1000*num) = indexedGainChord nodes num chordScale := by
  let q := p.index
  let a := nodes q
  let b := nodes (q+1)
  let x := 1000*num
  let j := x%chordScale
  have hi : x/chordScale = q :=
    Nat.div_eq_of_lt_le (h.2.1 ▸ hl) (h.2.2.1 ▸ hu)
  have hrem : j = x-q*chordScale := by
    have he := Nat.mod_add_div x chordScale
    rw [hi,mul_comm chordScale q] at he
    change j+q*chordScale = x at he
    omega
  have hd : 0 < chordScale := by decide +kernel
  have hj : j ≤ chordScale := (Nat.mod_lt _ hd).le
  have hab : a ≤ b := h.2.2.2.2.2
  have hf : a*(chordScale-j)+b*j = a*chordScale+(b-a)*j := calc
    _ = a*(chordScale-j)+(a+(b-a))*j := by rw [Nat.add_sub_of_le hab]
    _ = a*((chordScale-j)+j)+(b-a)*j := by ring
    _ = _ := by rw [Nat.sub_add_cancel hj]
  change p.value x =
    (if x/chordScale=1000 then nodes (x/chordScale)
    else (nodes (x/chordScale)*(chordScale-j)+nodes (x/chordScale+1)*j)/chordScale)
  rw [hi,ite_eq_right h.1]
  change p.value x = (a*(chordScale-j)+b*j)/chordScale
  rw [hf,mul_comm a chordScale,Nat.mul_add_div hd]
  simp only [GainChordCache.value,h.2.1,h.2.2.2.1,h.2.2.2.2.1,hrem,q,a,b]

structure GainSegmentCache where
  preferred : GainChordCache
  previous : GainChordCache

abbrev GainSegmentCache.Valid (p : GainSegmentCache) (nodes : ℕ → ℕ) : Prop :=
  p.preferred.Valid nodes ∧ p.previous.Valid nodes

def checkGainCache (nodes : ℕ → ℕ) (cache : List GainSegmentCache) : Bool :=
  cache.all (fun v => decide (v.Valid nodes))

private def useGainCache (nodes : ℕ → ℕ) (p : GainSegmentCache) (num : ℕ) : ℕ :=
  let x := 1000*num
  if p.preferred.left ≤ x ∧ x < p.preferred.right then p.preferred.value x
  else if p.previous.left ≤ x ∧ x < p.previous.right then p.previous.value x
  else indexedGainChord nodes num chordScale

private theorem useGainCache_eq {nodes : ℕ → ℕ} {p : GainSegmentCache}
    (h : p.Valid nodes) (num : ℕ) :
    useGainCache nodes p num = indexedGainChord nodes num chordScale := by
  dsimp only [useGainCache]
  split_ifs with h₁ h₂
  · exact GainChordCache.value_eq h.1 h₁.1 h₁.2
  · exact GainChordCache.value_eq h.2 h₂.1 h₂.2
  · rfl

private def warmedPairTerms (pair gates : GroupTails) (nodes : ℕ → ℕ) :
    ℕ → Box → ℕ → List GainSegmentCache → ℕ
  | _,_,0,_ => 0
  | i,a,left+1,[] => groupedPairTerms pair gates nodes i a (left+1)
  | i,a,left+1,entry::cache =>
    let b := groupedPairAt pair (i+1)
    let w := (a.lo-b.hi).toNat
    let gate := smallGateUpper (groupedTailAt gates (anchorShift i)).hi
    w*useGainCache nodes entry gate+warmedPairTerms pair gates nodes (i+1) b left cache

private theorem warmedPairTerms_eq (pair gates : GroupTails) (nodes : ℕ → ℕ)
    (i : ℕ) (a : Box) (left : ℕ) (cache : List GainSegmentCache)
    (h : ∀ v ∈ cache, v.Valid nodes) :
    warmedPairTerms pair gates nodes i a left cache = groupedPairTerms pair gates nodes i a left := by
  induction left generalizing i a cache with
  | zero => rfl
  | succ left ih =>
    cases cache with
    | nil => rfl
    | cons entry cache =>
      have hx : entry.Valid nodes := h _ List.mem_cons_self
      have ht : ∀ v ∈ cache, v.Valid nodes := fun v hv => h _ (List.mem_cons_of_mem _ hv)
      simp only [warmedPairTerms,groupedPairTerms,useGainCache_eq hx,ih _ _ _ ht,chordScale]

private def warmedPairSurvival (nodes : ℕ → ℕ) (y c : ℤ) (cache : List GainSegmentCache) : ℕ :=
  if 0 ≤ y ∧ y+440000 ≤ 9000000 ∧ 0 ≤ y-c ∧ y-c+440000 ≤ 9000000 then
    let pair := groupTails y
    let gates := groupTails (y-c)
    warmedPairTerms pair gates nodes 0 (groupedPairAt pair 0) 6 cache
  else groupedPairSurvival nodes y c

private theorem warmedPairSurvival_eq (nodes : ℕ → ℕ) (y c : ℤ) (cache : List GainSegmentCache)
    (h : ∀ v ∈ cache, v.Valid nodes) :
    warmedPairSurvival nodes y c cache = groupedPairSurvival nodes y c := by
  unfold warmedPairSurvival
  split_ifs with hv
  · rw [groupedPairSurvival,ite_eq_left hv,warmedPairTerms_eq _ _ _ _ _ _ _ h]
  · rfl

private def checkWarmed (nodes : ℕ → ℕ) (n r cap c i : ℕ)
    (cache : List GainSegmentCache) (row : CellEndpoint) : Bool :=
  decide (2000000 ≤ row.lower) && decide (row.lower ≤ row.upper) && decide (row.upper ≤ 8000000) &&
    decide (c ≤ row.lower) &&
    decide (cellMassNumerator (i+1)*(smallTailScale*gainScale) ≤
      warmedPairSurvival nodes row.lower c cache*cellMassDenominator n) &&
    (if i=0 then decide (row.upper=8000000) else
      decide (3*cap*(smallAnchorTail row.upper).hi*cellMassDenominator n ≤ cellMassNumerator i*r*smallTailScale))

private theorem checkWarmed_eq (nodes : ℕ → ℕ) (n r cap c i : ℕ)
    (cache : List GainSegmentCache) (row : CellEndpoint) (h : ∀ v ∈ cache, v.Valid nodes) :
    checkWarmed nodes n r cap c i cache row = CellEndpoint.checkGrouped nodes n r cap c i row := by
  simp only [checkWarmed,CellEndpoint.checkGrouped,warmedPairSurvival_eq _ _ _ _ h]

/-- Use the same checked chords for each cell in a numeric block. -/
def checkWarmedCells (nodes : ℕ → ℕ) (n r cap c : ℕ) (cache : List GainSegmentCache) :
    ℕ → List CellEndpoint → Bool
  | _,[] => true
  | i,row::rows => checkWarmed nodes n r cap c i cache row &&
    checkWarmedCells nodes n r cap c cache (i+1) rows

theorem checkWarmedCells_eq (nodes : ℕ → ℕ) (n r cap c i : ℕ) (rows : List CellEndpoint)
    (cache : List GainSegmentCache) (h : checkGainCache nodes cache = true) :
    checkWarmedCells nodes n r cap c cache i rows = checkGroupedCells nodes n r cap c i rows := by
  have hc : ∀ v ∈ cache, v.Valid nodes := by
    intro v hv
    exact of_decide_eq_true (List.all_eq_true.mp h _ hv)
  induction rows generalizing i with
  | nil => rfl
  | cons row rows ih =>
    simp only [checkWarmedCells,checkGroupedCells,checkWarmed_eq _ _ _ _ _ _ _ _ hc,ih]

end V8.RealModel.ScreenGrid

#print axioms V8.RealModel.ScreenGrid.checkWarmedCells_eq
