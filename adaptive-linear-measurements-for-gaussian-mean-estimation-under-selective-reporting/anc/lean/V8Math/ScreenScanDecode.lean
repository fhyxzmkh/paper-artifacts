import V8Math.ScreenScan
import V8Math.ScreenReplayRead

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace V8.RealModel
noncomputable section
namespace ScreenReadPlan

private def ScanMeasured {X : Type} [MeasurableSpace X] (u : X → ScanState) : Prop :=
  Measurable (fun x => (u x).used) ∧
    Measurable (fun x => (u x).retained) ∧
    Measurable (fun x => (u x).total) ∧
    Measurable (fun x => (u x).failed)

private theorem ScanMeasured.ite {X : Type} [MeasurableSpace X]
    {u v : X → ScanState} {s : Set X} [DecidablePred (fun x : X => x ∈ s)] (hs : MeasurableSet s)
    (hu : ScanMeasured u) (hv : ScanMeasured v) :
    ScanMeasured (s.piecewise u v) := by
  have he {Y : Type} (p : ScanState → Y) :
      (fun x => p (s.piecewise u v x)) = s.piecewise (p ∘ u) (p ∘ v) := by
    funext x
    by_cases h : x ∈ s <;> simp [Set.piecewise,h]
  refine ⟨?_,?_,?_,?_⟩
  · rw [he]; exact Measurable.piecewise hs hu.1 hv.1
  · rw [he]; exact Measurable.piecewise hs hu.2.1 hv.2.1
  · rw [he]; exact Measurable.piecewise hs hu.2.2.1 hv.2.2.1
  · rw [he]; exact Measurable.piecewise hs hu.2.2.2 hv.2.2.2

private theorem ScanMeasured.keep {X : Type} [MeasurableSpace X]
    {u : X → ScanState} {v : X → ℝ} (hu : ScanMeasured u) (hv : Measurable v) :
    ScanMeasured (fun x => (u x).keep (v x)) :=
  ⟨hu.1,hu.2.1.add measurable_const,hu.2.2.1.add hv,hu.2.2.2⟩

private theorem ScanMeasured.consume {X : Type} [MeasurableSpace X]
    {u : X → ScanState} (hu : ScanMeasured u) :
    ScanMeasured (fun x => (u x).consume) :=
  ⟨hu.1.add measurable_const,hu.2.1,hu.2.2.1,hu.2.2.2⟩

private theorem ScanMeasured.fail {X : Type} [MeasurableSpace X]
    {u : X → ScanState} (hu : ScanMeasured u) :
    ScanMeasured (fun x => ⟨(u x).used,(u x).retained,(u x).total,true⟩) :=
  ⟨hu.1,hu.2.1,hu.2.2.1,measurable_const⟩

private theorem scanStep_measured {X : Type} [MeasurableSpace X]
    (k r i : ℕ) (α : ℝ) {opening blocks : X → ℕ}
    {count : X → ℕ → ℝ → ℕ} {u : X → ScanState} {v coin : X → ℝ}
    (ho : Measurable opening) (hb : Measurable blocks)
    (hc : Measurable (fun z : X × ℕ × ℝ => count z.1 z.2.1 z.2.2))
    (hu : ScanMeasured u) (hv : Measurable v) (hw : Measurable coin) :
    ScanMeasured (fun x => scanStep k (opening x) (blocks x) r α (count x) (u x) i (v x) (coin x)) := by
  have hStopped : MeasurableSet {x | (u x).failed = true ∨ k ≤ (u x).retained ∨ opening x ≤ i} :=
    (measurableSet_eq_fun hu.2.2.2 measurable_const).union
      ((measurableSet_le measurable_const hu.2.1).union (measurableSet_le ho measurable_const))
  have hImmediate : MeasurableSet {x | coin x < α} := measurableSet_lt hw measurable_const
  have hAvailable : MeasurableSet {x | (u x).used < blocks x} := measurableSet_lt hu.1 hb
  have hGate : MeasurableSet {x | coin x < screenGate r α (count x (u x).used (v x))} :=
    measurableSet_lt hw ((measurable_of_countable (screenGate r α)).comp
      (hc.comp (measurable_id.prodMk (hu.1.prodMk hv))))
  simp only [scanStep]
  exact ScanMeasured.ite hStopped hu
    (ScanMeasured.ite hImmediate (hu.keep hv)
      (ScanMeasured.ite hAvailable
        (ScanMeasured.ite hGate (hu.consume.keep hv) hu.consume) hu.fail))

private theorem scan_measured {X : Type} [MeasurableSpace X]
    (k r : ℕ) (α : ℝ) {opening blocks : X → ℕ} {count : X → ℕ → ℝ → ℕ}
    {v coin : ℕ → X → ℝ} {u : X → ScanState}
    (ho : Measurable opening) (hb : Measurable blocks)
    (hc : Measurable (fun z : X × ℕ × ℝ => count z.1 z.2.1 z.2.2))
    (hv : ∀ i, Measurable (v i)) (hw : ∀ i, Measurable (coin i)) (hu : ScanMeasured u) (t : ℕ) :
    ScanMeasured (fun x => scan k (opening x) (blocks x) r α (count x)
      (fun i => v i x) (fun i => coin i x) (u x) t) := by
  induction t with
  | zero => exact hu
  | succ i ih => exact scanStep_measured k r i α ho hb hc ih (hv i) (hw i)


variable {N m : ℕ} (c : ScreenReadPlan N m)

def screenSeed : QuerySeed :=
  ⟨Reports (c.pairs+c.pairs),inferInstance,uniformSample (c.pairs+c.pairs),inferInstance⟩

def openingCount (y : BatchReplay.Answers m) : ℕ := slotCount (c.qualified y)
def blocksAvailable (y : BatchReplay.Answers m) : ℕ :=
  screenCorrectionBlocks c.pairs m (c.openingCount y) c.correctionSize

private theorem openingCount_meas : Measurable c.openingCount :=
  (measurable_of_countable slotCount).comp c.qualified_meas

private theorem blocksAvailable_meas : Measurable c.blocksAvailable :=
  (measurable_of_countable (screenCorrectionBlocks c.pairs m · c.correctionSize)).comp c.openingCount_meas

private theorem selectedRead_meas (i : Fin c.candidateCount) :
    Measurable (fun y : BatchReplay.Answers m => c.selectedRead y i) :=
  (measurable_pi_apply i).comp ((BatchReplay.packedAnswers_meas m c.candidateCount).comp
    ((measurable_const.prodMk c.secondMask_meas).prodMk measurable_id))

def leftValue (y : BatchReplay.Answers m) (i : Fin c.pairs) : ℝ :=
  c.selectedRead y (Fin.castAdd (28*(c.correctionSize-1)) i)

def rightValue (y : BatchReplay.Answers m) (i : Fin c.pairs) : ℝ :=
  c.leftValue y i-c.diffs y i

def sideKey (upper : Bool) (y : BatchReplay.Answers m) (i : Fin c.pairs) : ℝ :=
  if upper then -(max (c.leftValue y i) (c.rightValue y i))
  else min (c.leftValue y i) (c.rightValue y i)

private theorem sideKey_meas (upper : Bool) (i : Fin c.pairs) :
    Measurable (fun y => c.sideKey upper y i) := by
  have hL : Measurable (fun y => c.leftValue y i) := c.selectedRead_meas _
  have hR : Measurable (fun y => c.rightValue y i) := hL.sub (measurable_pi_apply _)
  cases upper
  · exact hL.min hR
  · exact (hL.max hR).neg

def sortKey (upper : Bool) (y : BatchReplay.Answers m) (i : Fin c.pairs) : ℝ :=
  if c.qualified y i then c.sideKey upper y i
  else 1+∑ j : Fin c.pairs, |c.sideKey upper y j|

theorem sortKey_qualified_lt (upper : Bool) (y : BatchReplay.Answers m)
    {i j : Fin c.pairs} (hi : c.qualified y i = true) (hj : c.qualified y j = false) :
    c.sortKey upper y i < c.sortKey upper y j := by
  have hb := Finset.single_le_sum (f := fun q : Fin c.pairs => |c.sideKey upper y q|)
    (fun q _ => abs_nonneg (c.sideKey upper y q)) (Finset.mem_univ i)
  simp only [sortKey,hi,hj,ite_true,Bool.false_eq_true,ite_false]
  linarith only [hb,le_abs_self (c.sideKey upper y i)]

private theorem sortKey_meas (upper : Bool) : Measurable (c.sortKey upper) := by
  apply Measurable.of_eval
  intro i
  have hsum : Measurable (fun y : BatchReplay.Answers m => ∑ j : Fin c.pairs, |c.sideKey upper y j|) :=
    Finset.measurable_sum Finset.univ (fun j _ => continuous_abs.measurable.comp (c.sideKey_meas upper j))
  exact Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply i).comp c.qualified_meas) measurable_const)
    (c.sideKey_meas upper i) (measurable_const.add hsum)

def candidate (upper : Bool) (i : ℕ) (y : BatchReplay.Answers m) : ℝ :=
  if h : i < c.pairs then
    if upper then -(Ranks.order ⟨i,h⟩ (c.sortKey upper y))
    else Ranks.order ⟨i,h⟩ (c.sortKey upper y)
  else 0

private theorem candidate_meas (upper : Bool) (i : ℕ) : Measurable (c.candidate upper i) := by
  change Measurable (fun y => c.candidate upper i y)
  by_cases hi : i < c.pairs
  · have h := (Ranks.order_meas (⟨i,hi⟩ : Fin c.pairs)).comp (c.sortKey_meas upper)
    cases upper
    · simpa only [candidate,dite_eq_left hi,Bool.false_eq_true,ite_false,Function.comp_def] using h
    · simp only [candidate,dite_eq_left hi,ite_true]
      exact h.neg
  · simp [candidate,hi]

def correctionSlot (b : Fin 28) (j : Fin (c.correctionSize-1)) : Fin c.candidateCount :=
  Fin.natAdd c.pairs ⟨b.val*(c.correctionSize-1)+j.val,by
    have h := Nat.mul_le_mul_right (c.correctionSize-1) (Nat.succ_le_of_lt b.isLt)
    rw [Nat.succ_mul] at h
    have := j.isLt
    omega⟩

def blockCount (upper : Bool) (b : ℕ) (y : BatchReplay.Answers m) (v : ℝ) : ℕ :=
  if hb : b < 28 then
    ∑ j : Fin (c.correctionSize-1),
      if upper then
        if c.selectedRead y (c.correctionSlot ⟨b,hb⟩ j) < v-c.threshold then 1 else 0
      else
        if v+c.threshold < c.selectedRead y (c.correctionSlot ⟨b,hb⟩ j) then 1 else 0
  else 0

private theorem blockCount_meas (upper : Bool) :
    Measurable (fun z : ℕ × BatchReplay.Answers m × ℝ => c.blockCount upper z.1 z.2.1 z.2.2) := by
  apply measurable_from_prod_countable_right
  intro b
  by_cases hb : b < 28
  · simp only [blockCount,dite_eq_left hb]
    apply Finset.measurable_sum
    intro j _
    have h := (c.selectedRead_meas (c.correctionSlot ⟨b,hb⟩ j)).comp
      (measurable_fst : Measurable (Prod.fst : BatchReplay.Answers m × ℝ → _))
    cases upper
    · simp only [Bool.false_eq_true,ite_false]
      exact Measurable.ite (measurableSet_lt (measurable_snd.add measurable_const) h) measurable_const measurable_const
    · simp only [ite_true]
      exact Measurable.ite (measurableSet_lt h (measurable_snd.sub measurable_const)) measurable_const measurable_const
  · simp [blockCount,hb]

def scanCoin (c : ScreenReadPlan N m) (upper : Bool) (i : ℕ) (s : c.screenSeed.space) : ℝ :=
  if hi : i < c.pairs then
    s (if upper then Fin.castAdd c.pairs ⟨i,hi⟩ else Fin.natAdd c.pairs ⟨i,hi⟩)
  else 0

private theorem scanCoin_meas (upper : Bool) (i : ℕ) :
    Measurable (c.scanCoin upper i) := by
  change Measurable (fun s => c.scanCoin upper i s)
  by_cases hi : i < c.pairs
  · simp only [scanCoin,dite_eq_left hi]
    exact measurable_pi_apply _
  · simp [scanCoin,hi]

def runSide (α : ℝ) (upper : Bool) (s : c.screenSeed.space) (y : BatchReplay.Answers m)
    (initial : ScanState) : ScanState :=
  scan c.retained (c.openingCount y) (c.blocksAvailable y) c.correctionSize α
    (fun i v => c.blockCount upper i y v) (fun i => c.candidate upper i y)
    (fun i => c.scanCoin upper i s) initial c.pairs

private theorem runSide_measured (α : ℝ) (upper : Bool) {X : Type} [MeasurableSpace X]
    {s : X → c.screenSeed.space} {y : X → BatchReplay.Answers m} {u : X → ScanState}
    (hs : Measurable s) (hy : Measurable y) (hu : ScanMeasured u) :
    ScanMeasured (fun x => c.runSide α upper (s x) (y x) (u x)) := by
  have hc := (c.blockCount_meas upper).comp ((measurable_fst.comp measurable_snd).prodMk
    ((hy.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  exact scan_measured c.retained c.correctionSize α (c.openingCount_meas.comp hy)
    (c.blocksAvailable_meas.comp hy) hc (fun i => (c.candidate_meas upper i).comp hy)
    (fun i => (c.scanCoin_meas upper i).comp hs) hu c.pairs

def lowerStart (u : ScanState) : ScanState := ⟨u.used,0,0,u.failed⟩

def scanReadout (α : ℝ) (z : c.input c.screenSeed.space) : ℝ :=
  let y := z.2.2.2
  let u := c.runSide α true z.1 y (.begin 0)
  let v := c.runSide α false z.1 y (lowerStart u)
  if c.openingCount y < c.retained ∨ m-c.pairs < c.openingCount y ∨
      u.retained ≠ c.retained ∨ v.retained ≠ c.retained ∨ v.failed = true then 0
  else (u.total+v.total)/(2*(c.retained:ℝ))

theorem scanReadout_meas (α : ℝ) : Measurable (c.scanReadout α) := by
  let y := fun z : c.input c.screenSeed.space => z.2.2.2
  let u := fun z : c.input c.screenSeed.space => c.runSide α true z.1 (y z) (.begin 0)
  let v := fun z : c.input c.screenSeed.space => c.runSide α false z.1 (y z) (lowerStart (u z))
  have hy : Measurable y := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have ho := c.openingCount_meas.comp hy
  have hu : ScanMeasured u := c.runSide_measured α true measurable_fst hy
    ⟨measurable_const,measurable_const,measurable_const,measurable_const⟩
  have hv : ScanMeasured v := c.runSide_measured α false measurable_fst hy
    ⟨hu.1,measurable_const,measurable_const,hu.2.2.2⟩
  have hAbort : MeasurableSet {z : c.input c.screenSeed.space |
      c.openingCount (y z) < c.retained ∨ m-c.pairs < c.openingCount (y z) ∨
      (u z).retained ≠ c.retained ∨ (v z).retained ≠ c.retained ∨ (v z).failed = true} :=
    (measurableSet_lt ho measurable_const).union ((measurableSet_lt measurable_const ho).union
      (((measurableSet_eq_fun hu.2.1 measurable_const).compl).union
        (((measurableSet_eq_fun hv.2.1 measurable_const).compl).union
          (measurableSet_eq_fun hv.2.2.2 measurable_const))))
  exact Measurable.ite hAbort measurable_const ((hu.2.2.1.add hv.2.2.1).div_const _)

def screenedStrategy (α : ℝ) : QueryStrategy N m :=
  c.strategy c.screenSeed (c.scanReadout_meas α)

theorem screenedStrategy_fits (α : ℝ) : (c.screenedStrategy α).Fits 2 :=
  c.strategy_fits c.screenSeed (c.scanReadout_meas α)
end ScreenReadPlan
end
end V8.RealModel