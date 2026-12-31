import V8Math.ScreenRoundedEnvelope

set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace V8.RealModel.ScreenGrid

def highAggregate : List RoundedGridCell → MomentAccumulator
  | [] => .empty
  | c::cs => (c.atValue c.upper).merge (highAggregate cs)

theorem lowAggregate_append (a b : List RoundedGridCell) :
    lowAggregate (a++b) = (lowAggregate a).merge (lowAggregate b) := by
  induction a with
  | nil => simp only [List.nil_append,lowAggregate,MomentAccumulator.empty_merge]
  | cons c a ih => simp only [List.cons_append,lowAggregate,ih,MomentAccumulator.merge_assoc]

theorem highAggregate_append (a b : List RoundedGridCell) :
    highAggregate (a++b) = (highAggregate a).merge (highAggregate b) := by
  induction a with
  | nil => simp only [List.nil_append,highAggregate,MomentAccumulator.empty_merge]
  | cons c a ih => simp only [List.cons_append,highAggregate,ih,MomentAccumulator.merge_assoc]

theorem explicitCuts_append_mem (a b : List RoundedGridCell) (f : MomentAccumulator)
    {x : MomentAccumulator} (hx : x ∈ explicitCuts f (a++b)) :
    (∃ y ∈ explicitCuts f a, x = y.merge (lowAggregate b)) ∨
      x ∈ explicitCuts (f.merge (highAggregate a)) b := by
  induction a generalizing f with
  | nil => exact Or.inr (by simpa only [highAggregate,MomentAccumulator.merge_empty,List.nil_append] using hx)
  | cons c a ih =>
    simp only [List.cons_append,explicitCuts,List.mem_cons] at hx
    rcases hx with hx|hx
    · refine Or.inl ⟨f.merge (lowAggregate (c::a)),List.mem_cons_self,?_⟩
      change x = f.merge (lowAggregate ((c::a)++b)) at hx
      rw [lowAggregate_append,← MomentAccumulator.merge_assoc] at hx
      exact hx
    · rcases ih (f.merge (c.atValue c.upper)) hx with ⟨y,hy,hxy⟩|hx
      · exact Or.inl ⟨y,List.mem_cons_of_mem _ hy,hxy⟩
      · exact Or.inr (by simpa only [highAggregate,MomentAccumulator.merge_assoc] using hx)

structure GridCutBounds where
  lowMean : ℤ
  variance : ℤ
  raised : ℤ
  modified : ℤ
  deriving DecidableEq

def GridCutBounds.Holds (cfg : GridCutBounds) (n k : ℕ) (s : MomentAccumulator) : Prop :=
  cfg.lowMean ≤ s.mean ∧ centeredVarianceNumerator n s ≤ cfg.variance ∧
    raisedVarianceNumerator n k s cfg.lowMean ≤ cfg.raised ∧
    modifiedRaisedNumerator n k s cfg.lowMean ≤ cfg.modified

def GridCutBounds.check (cfg : GridCutBounds) (n k : ℕ) (s : MomentAccumulator) : Bool :=
  decide (cfg.lowMean ≤ s.mean) && decide (centeredVarianceNumerator n s ≤ cfg.variance) &&
    decide (raisedVarianceNumerator n k s cfg.lowMean ≤ cfg.raised) &&
    decide (modifiedRaisedNumerator n k s cfg.lowMean ≤ cfg.modified)

theorem GridCutBounds.check_iff (cfg : GridCutBounds) (n k : ℕ) (s : MomentAccumulator) :
    cfg.check n k s = true ↔ cfg.Holds n k s := by
  simp [check,Holds,and_assoc]

def GridCutBounds.Block (cfg : GridCutBounds) (n k : ℕ) (cells : List RoundedGridCell)
    (a b c d : MomentAccumulator) : Prop :=
  a.merge (highAggregate cells) = c ∧ (lowAggregate cells).merge d = b ∧
    ∀ z ∈ explicitCuts a cells, cfg.Holds n k (z.merge d)

def GridCutBounds.checkBlock (cfg : GridCutBounds) (n k : ℕ) (cells : List RoundedGridCell)
    (a b c d : MomentAccumulator) : Bool :=
  decide (a.merge (highAggregate cells) = c) && decide ((lowAggregate cells).merge d = b) &&
    (cutPrefixScan a (cutSuffixes cells).2).all (fun z => cfg.check n k (z.merge d))

theorem GridCutBounds.checkBlock_sound {cfg : GridCutBounds} {n k : ℕ} {cells : List RoundedGridCell}
    {a b c d : MomentAccumulator} (h : cfg.checkBlock n k cells a b c d = true) :
    cfg.Block n k cells a b c d := by
  simpa only [checkBlock,Block,Bool.and_eq_true,decide_eq_true_eq,and_assoc,cutPrefixScan_eq,
    List.all_eq_true,GridCutBounds.check_iff] using h

theorem GridCutBounds.Block.append {cfg : GridCutBounds} {n k : ℕ} {a b c d e f : MomentAccumulator}
    {xs ys : List RoundedGridCell}
    (h₁ : cfg.Block n k xs a b c d) (h₂ : cfg.Block n k ys c d e f) :
    cfg.Block n k (xs++ys) a b e f := by
  refine ⟨?_,?_,?_⟩
  · rw [highAggregate_append,← MomentAccumulator.merge_assoc,h₁.1,h₂.1]
  · rw [lowAggregate_append,MomentAccumulator.merge_assoc,h₂.2.1,h₁.2.1]
  · intro x hx
    rcases explicitCuts_append_mem xs ys a hx with ⟨y,hy,hxy⟩|hx
    · rw [hxy,MomentAccumulator.merge_assoc,h₂.2.1]
      exact h₁.2.2 y hy
    · rw [h₁.1] at hx
      exact h₂.2.2 x hx

theorem GridCutBounds.Block.cuts {cfg : GridCutBounds} {n k : ℕ} {cells : List RoundedGridCell}
    {b c : MomentAccumulator} (h : cfg.Block n k cells .empty b c .empty) :
    ∀ z ∈ roundedCutMoments cells, cfg.Holds n k z := by
  intro z hz
  rw [roundedCutMoments,cutPrefixScan_eq] at hz
  simpa only [MomentAccumulator.merge_empty] using h.2.2 z hz

theorem integerUpper_le {f : MomentAccumulator → ℤ} {data : List MomentAccumulator}
    {bound : ℤ} (h0 : 0 ≤ bound) (h : ∀ a ∈ data, f a ≤ bound) :
    integerUpper f data ≤ bound := by
  induction data with
  | nil => exact h0
  | cons a as ih =>
    exact max_le (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

def GridCutBounds.envelope (cfg : GridCutBounds) (n k : ℕ) : ℤ :=
  max (50*cfg.variance+roundedEnvelopeDenominator n k) (25*cfg.raised+5*cfg.modified)

theorem GridCutBounds.envelope_ge {cfg : GridCutBounds} {n k : ℕ} {cells : List RoundedGridCell}
    {b c : MomentAccumulator} (h : cfg.Block n k cells .empty b c .empty)
    (hV : 0 ≤ cfg.variance) (hF : 0 ≤ cfg.raised) (hG : 0 ≤ cfg.modified) :
    gridEnvelopeNumerator n k cfg.lowMean (roundedCutMoments cells) ≤ cfg.envelope n k := by
  have hV' := integerUpper_le hV fun a ha => (h.cuts a ha).2.1
  have hF' := integerUpper_le hF fun a ha => (h.cuts a ha).2.2.1
  have hG' := integerUpper_le hG fun a ha => (h.cuts a ha).2.2.2
  apply max_le_max <;> linarith only [hV',hF',hG']

end V8.RealModel.ScreenGrid