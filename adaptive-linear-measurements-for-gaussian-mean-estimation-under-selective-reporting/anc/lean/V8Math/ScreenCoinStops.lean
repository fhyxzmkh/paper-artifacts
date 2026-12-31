import V8Math.ScreenScanDecode
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Function
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace V8.RealModel.ScreenReadPlan
noncomputable section

open private ScanMeasured scanStep_measured openingCount_meas blocksAvailable_meas
  blockCount_meas candidate_meas scanCoin_meas from V8Math.ScreenScanDecode

/-- The index where a scan first becomes inactive, or the end of its available fuel. -/
private def drawStop (k opening blocks r : ℕ) (α : ℝ)
    (count : ℕ → ℝ → ℕ) (candidate coin : ℕ → ℝ) : ℕ → ℕ → ScanState → ℕ
  | 0, i, _ => i
  | fuel+1, i, u =>
    if u.failed = true ∨ k ≤ u.retained ∨ opening ≤ i then i
    else drawStop k opening blocks r α count candidate coin fuel (i+1)
      (scanStep k opening blocks r α count u i (candidate i) (coin i))

private theorem drawStop_range (k opening blocks r : ℕ) (α : ℝ)
    (count : ℕ → ℝ → ℕ) (candidate coin : ℕ → ℝ) (fuel i : ℕ) (u : ScanState) :
    i ≤ drawStop k opening blocks r α count candidate coin fuel i u ∧
      drawStop k opening blocks r α count candidate coin fuel i u ≤ i+fuel := by
  induction fuel generalizing i u with
  | zero => simp [drawStop]
  | succ fuel ih =>
    rw [drawStop]
    split
    · omega
    · obtain ⟨hl,hr⟩ := ih (i+1) (scanStep k opening blocks r α count u i (candidate i) (coin i))
      exact ⟨by omega,by omega⟩

private theorem drawStop_prefix (k opening blocks r : ℕ) (α : ℝ)
    (count : ℕ → ℝ → ℕ) (candidate x z : ℕ → ℝ) (fuel i : ℕ) (u : ScanState)
    (h : ∀ j < drawStop k opening blocks r α count candidate x fuel i u, x j = z j) :
    drawStop k opening blocks r α count candidate x fuel i u =
      drawStop k opening blocks r α count candidate z fuel i u := by
  induction fuel generalizing i u with
  | zero => rfl
  | succ fuel ih =>
    by_cases hs : u.failed = true ∨ k ≤ u.retained ∨ opening ≤ i
    · simp only [drawStop,ite_eq_left hs]
    · simp only [drawStop,ite_eq_right hs] at h ⊢
      have hl := (drawStop_range k opening blocks r α count candidate x fuel (i+1)
        (scanStep k opening blocks r α count u i (candidate i) (x i))).1
      have he := h i (show i < _ by omega)
      rw [he] at h ⊢
      exact ih _ _ h

private theorem drawStop_meas {X : Type} [MeasurableSpace X] (k r : ℕ)
    (α : ℝ) {opening blocks : X → ℕ} {count : X → ℕ → ℝ → ℕ}
    {candidate coin : ℕ → X → ℝ} (ho : Measurable opening) (hb : Measurable blocks)
    (hc : Measurable (fun z : X × ℕ × ℝ => count z.1 z.2.1 z.2.2))
    (hv : ∀ i, Measurable (candidate i)) (hw : ∀ i, Measurable (coin i))
    (fuel i : ℕ) {u : X → ScanState} (hu : ScanMeasured u) :
    Measurable (fun x => drawStop k (opening x) (blocks x) r α (count x)
      (fun j => candidate j x) (fun j => coin j x) fuel i (u x)) := by
  induction fuel generalizing i u with
  | zero => exact measurable_const
  | succ fuel ih =>
    have hs : MeasurableSet {x | (u x).failed = true ∨ k ≤ (u x).retained ∨ opening x ≤ i} :=
      (measurableSet_eq_fun hu.2.2.2 measurable_const).union
        ((measurableSet_le measurable_const hu.2.1).union (measurableSet_le ho measurable_const))
    have hstep := scanStep_measured k r i α ho hb hc hu (hv i) (hw i)
    exact Measurable.ite hs measurable_const (ih (i+1) hstep)

private theorem drawStop_active (k opening blocks r : ℕ) (α : ℝ)
    (count : ℕ → ℝ → ℕ) (candidate coin : ℕ → ℝ) (u : ScanState) (fuel i j : ℕ)
    (hi : i ≤ j) (hj : j < drawStop k opening blocks r α count candidate coin fuel i
      (scan k opening blocks r α count candidate coin u i)) :
    let v := scan k opening blocks r α count candidate coin u j
    ¬ (v.failed = true ∨ k ≤ v.retained ∨ opening ≤ j) := by
  induction fuel generalizing i with
  | zero =>
    change j < i at hj
    omega
  | succ fuel ih =>
    let v := scan k opening blocks r α count candidate coin u i
    have hs : ¬ (v.failed = true ∨ k ≤ v.retained ∨ opening ≤ i) := by
      intro h
      change j < drawStop k opening blocks r α count candidate coin (fuel+1) i v at hj
      rw [drawStop,ite_eq_left h] at hj
      omega
    by_cases h : j = i
    · simpa only [h] using hs
    · have hj' : j < drawStop k opening blocks r α count candidate coin fuel (i+1)
          (scan k opening blocks r α count candidate coin u (i+1)) := by
        change j < drawStop k opening blocks r α count candidate coin (fuel+1) i v at hj
        rw [drawStop,ite_eq_right hs] at hj
        simpa only [scan] using hj
      exact ih (i+1) (by omega) hj'


private theorem drawStop_exit (k opening blocks r : ℕ) (α : ℝ)
    (count : ℕ → ℝ → ℕ) (candidate coin : ℕ → ℝ) (u : ScanState) (fuel i : ℕ)
    (h : drawStop k opening blocks r α count candidate coin fuel i
      (scan k opening blocks r α count candidate coin u i) < i+fuel) :
    let j := drawStop k opening blocks r α count candidate coin fuel i
      (scan k opening blocks r α count candidate coin u i)
    let v := scan k opening blocks r α count candidate coin u j
    v.failed = true ∨ k ≤ v.retained ∨ opening ≤ j := by
  dsimp only
  induction fuel generalizing i with
  | zero =>
    change i < i+0 at h
    omega
  | succ fuel ih =>
    let v := scan k opening blocks r α count candidate coin u i
    by_cases hs : v.failed = true ∨ k ≤ v.retained ∨ opening ≤ i
    · have he : drawStop k opening blocks r α count candidate coin (fuel+1) i v = i := by
        rw [drawStop,ite_eq_left hs]
      rw [he]
      exact hs
    · have he : drawStop k opening blocks r α count candidate coin (fuel+1) i v =
          drawStop k opening blocks r α count candidate coin fuel (i+1)
            (scan k opening blocks r α count candidate coin u (i+1)) := by
        rw [drawStop,ite_eq_right hs,scan]
      rw [he] at h ⊢
      exact ih (i+1) (by omega)

private theorem scan_inactive_freeze (k opening blocks r : ℕ) (α : ℝ)
    (count : ℕ → ℝ → ℕ) (candidate coin : ℕ → ℝ) (u : ScanState) (i : ℕ)
    (h : let v := scan k opening blocks r α count candidate coin u i
      v.failed = true ∨ k ≤ v.retained ∨ opening ≤ i)
    (j : ℕ) (hj : i ≤ j) :
    scan k opening blocks r α count candidate coin u j =
      scan k opening blocks r α count candidate coin u i := by
  induction j,hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [scan,ih,scanStep]
    apply ite_eq_left
    rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by omega))

variable {N m : ℕ} (c : ScreenReadPlan N m)

def sideCoinDraws (α : ℝ) (upper : Bool) (s : c.screenSeed.space)
    (y : BatchReplay.Answers m) (u : ScanState) : Fin (c.pairs+1) :=
  ⟨drawStop c.retained (c.openingCount y) (c.blocksAvailable y) c.correctionSize α
      (fun b v => c.blockCount upper b y v) (fun i => c.candidate upper i y)
      (fun i => c.scanCoin upper i s) c.pairs 0 u, by
    have h := (drawStop_range c.retained (c.openingCount y) (c.blocksAvailable y)
      c.correctionSize α (fun b v => c.blockCount upper b y v) (fun i => c.candidate upper i y)
      (fun i => c.scanCoin upper i s) c.pairs 0 u).2
    omega⟩

theorem upperCoinDraws_meas (α : ℝ) :
    Measurable (fun z : c.screenSeed.space × BatchReplay.Answers m =>
      c.sideCoinDraws α true z.1 z.2 (.begin 0)) := by
  let X := c.screenSeed.space × BatchReplay.Answers m
  have ho := (openingCount_meas c).comp (measurable_snd : Measurable (Prod.snd : X → _))
  have hb := (blocksAvailable_meas c).comp (measurable_snd : Measurable (Prod.snd : X → _))
  have hc : Measurable (fun z : X × ℕ × ℝ => c.blockCount true z.2.1 z.1.2 z.2.2) :=
    (blockCount_meas c true).comp ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  have hu : ScanMeasured (fun _ : X => ScanState.begin 0) :=
    ⟨measurable_const,measurable_const,measurable_const,measurable_const⟩
  apply measurable_to_countable'
  intro t
  have h := drawStop_meas c.retained c.correctionSize α
    (count := fun (x : X) b v => c.blockCount true b x.2 v) ho hb hc
    (fun i => (candidate_meas c true i).comp measurable_snd)
    (fun i => (scanCoin_meas c true i).comp measurable_fst) c.pairs 0 hu
  have hE : {w : X | (c.sideCoinDraws α true w.1 w.2 (.begin 0)).val = t.val} =
      (fun w : X => c.sideCoinDraws α true w.1 w.2 (.begin 0)) ⁻¹' {t} := by
    ext w
    exact ⟨Fin.ext, congrArg Fin.val⟩
  rw [← hE]
  exact h (measurableSet_singleton t.val)

theorem upperCoinDraws_prefix (α : ℝ) (y : BatchReplay.Answers m)
    (s z : c.screenSeed.space)
    (h : ∀ j : Fin (c.pairs+c.pairs), j.val < (c.sideCoinDraws α true s y (.begin 0)).val →
      s j = z j) :
    c.sideCoinDraws α true s y (.begin 0) = c.sideCoinDraws α true z y (.begin 0) := by
  apply Fin.ext
  apply drawStop_prefix
  intro j hj
  have hs := (c.sideCoinDraws α true s y (.begin 0)).isLt
  change j < (c.sideCoinDraws α true s y (.begin 0)).val at hj
  have hj' : j < c.pairs := by omega
  simpa only [scanCoin,dite_eq_left hj',ite_true] using h (Fin.castAdd c.pairs ⟨j,hj'⟩) hj

/-- Each active coin smaller than the immediate threshold adds one acceptance. -/
theorem activeCoin_immediate (α : ℝ) (upper : Bool) (s : c.screenSeed.space)
    (y : BatchReplay.Answers m) (u : ScanState) {i : ℕ}
    (hi : i < (c.sideCoinDraws α upper s y u).val) (hcoin : c.scanCoin upper i s < α) :
    let v := fun j => scan c.retained (c.openingCount y) (c.blocksAvailable y)
      c.correctionSize α (fun b w => c.blockCount upper b y w) (fun j => c.candidate upper j y)
      (fun j => c.scanCoin upper j s) u j
    v (i+1) = (v i).keep (c.candidate upper i y) := by
  dsimp only
  have h := drawStop_active c.retained (c.openingCount y) (c.blocksAvailable y)
    c.correctionSize α (fun b w => c.blockCount upper b y w) (fun j => c.candidate upper j y)
    (fun j => c.scanCoin upper j s) u c.pairs 0 i (Nat.zero_le i) hi
  rw [scan, scanStep, ite_eq_right h, ite_eq_left hcoin]


/-- The state at the stopping index is the final replay state. -/
theorem runSide_eq_at_drawStop (α : ℝ) (upper : Bool) (s : c.screenSeed.space)
    (y : BatchReplay.Answers m) (u : ScanState) :
    c.runSide α upper s y u =
      scan c.retained (c.openingCount y) (c.blocksAvailable y) c.correctionSize α
        (fun b w => c.blockCount upper b y w) (fun j => c.candidate upper j y)
        (fun j => c.scanCoin upper j s) u (c.sideCoinDraws α upper s y u).val := by
  let v := fun j => scan c.retained (c.openingCount y) (c.blocksAvailable y) c.correctionSize α
    (fun b w => c.blockCount upper b y w) (fun j => c.candidate upper j y)
    (fun j => c.scanCoin upper j s) u j
  let j := (c.sideCoinDraws α upper s y u).val
  change v c.pairs = v j
  have hj : j ≤ c.pairs := Nat.le_of_lt_succ (c.sideCoinDraws α upper s y u).isLt
  rcases lt_or_eq_of_le hj with hlt|he
  · have hguard : (v j).failed = true ∨ c.retained ≤ (v j).retained ∨ c.openingCount y ≤ j :=
      drawStop_exit c.retained (c.openingCount y) (c.blocksAvailable y) c.correctionSize α
        (fun b w => c.blockCount upper b y w) (fun j => c.candidate upper j y)
        (fun j => c.scanCoin upper j s) u c.pairs 0 (by simpa only [j,sideCoinDraws,scan,Nat.zero_add] using hlt)
    exact scan_inactive_freeze c.retained (c.openingCount y) (c.blocksAvailable y) c.correctionSize α
      (fun b w => c.blockCount upper b y w) (fun j => c.candidate upper j y)
      (fun j => c.scanCoin upper j s) u j hguard c.pairs hj
  · rw [he]

end
end V8.RealModel.ScreenReadPlan
