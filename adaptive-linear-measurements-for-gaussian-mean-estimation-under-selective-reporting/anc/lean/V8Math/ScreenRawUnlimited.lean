import V8Math.ScreenUncappedFold
import V8Math.ScreenRawOutput

open MeasureTheory Set ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace V8.RealModel.ScreenReadPlan
noncomputable section

theorem scanStep_failed_mono (k O b r : ℕ) (α : ℝ) (count : ℕ → ℝ → ℕ)
    (u : ScanState) (j : ℕ) (x ucoin : ℝ) (h : u.failed = true) :
    (scanStep k O b r α count u j x ucoin).failed = true := by
  rw [scanStep,ite_eq_left (Or.inl h),h]

theorem scan_failed_mono {k O b r : ℕ} (α : ℝ) (count : ℕ → ℝ → ℕ)
    (a coin : ℕ → ℝ) (u : ScanState) (j : ℕ) (h : u.failed=true) :
    (scan k O b r α count a coin u j).failed=true := by
  induction j with
  | zero => exact h
  | succ j ih => exact scanStep_failed_mono _ _ _ _ α count _ _ _ _ ih

theorem scanStep_blocks_eq_of_no_failure {k O low high r : ℕ} (hB : low ≤ high) (α : ℝ)
    (count : ℕ → ℝ → ℕ) (u : ScanState) (j : ℕ) (v coin : ℝ)
    (h : (scanStep k O low r α count u j v coin).failed = false) :
    scanStep k O low r α count u j v coin = scanStep k O high r α count u j v coin := by
  by_cases hStop : u.failed=true ∨ k ≤ u.retained ∨ O ≤ j
  · simp only [scanStep,ite_eq_left hStop]
  rw [scanStep,scanStep,ite_eq_right hStop,ite_eq_right hStop]
  by_cases hCoin : coin < α
  · simp only [ite_eq_left hCoin]
  have hl : u.used < low := by
    by_contra hn
    simp only [scanStep,ite_eq_right hStop,ite_eq_right hCoin,ite_eq_right hn,Bool.true_eq_false] at h
  rw [ite_eq_right hCoin,ite_eq_right hCoin,ite_eq_left hl,ite_eq_left (hl.trans_le hB)]

theorem scan_blocks_eq_of_no_failure {k O low high r : ℕ} (hB : low ≤ high) (α : ℝ)
    (count : ℕ → ℝ → ℕ) (a coin : ℕ → ℝ) (u : ScanState) (j : ℕ)
    (h : (scan k O low r α count a coin u j).failed = false) :
    scan k O low r α count a coin u j = scan k O high r α count a coin u j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hp : (scan k O low r α count a coin u j).failed = false := by
      by_contra! hh
      have h' := scanStep_failed_mono k O low r α count _ j (a j) (coin j)
        (Bool.eq_true_of_ne_false hh)
      rw [scan,h'] at h
      exact Bool.noConfusion h
    have hh := ih hp
    unfold scan at h ⊢
    rw [← hh]
    exact scanStep_blocks_eq_of_no_failure hB α count _ j (a j) (coin j) h

def blockPrefix {a b : ℕ} {A : Type} (h : a ≤ b) (x : Fin b → A) : Fin a → A :=
  fun j => x (Fin.castLE h j)

theorem blockPrefix_law {a b : ℕ} (h : a ≤ b) {A : Type} [MeasurableSpace A]
    (P : Measure A) [IsProbabilityMeasure P] :
    MeasurePreserving (blockPrefix h) (copies P b) (copies P a) := by
  let f (j : Fin a) (x : Fin b → A) := x (Fin.castLE h j)
  have hf (j : Fin a) : Measurable (f j) := measurable_pi_apply _
  have hi : iIndepFun (fun j (x : Fin b → A) => x j) (copies P b) :=
    iIndepFun_pi (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  have he : Function.Injective (Fin.castLE h) := fun _ _ hh => Fin.ext (congrArg (fun i : Fin b => i.val) hh)
  have hd : iIndepFun f (copies P b) := hi.precomp he
  refine ⟨Measurable.of_eval hf,?_⟩
  change (copies P b).map (fun x j => f j x) = _
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun j => (hf j).aemeasurable)).mp hd]
  congr 1
  funext j
  exact (measurePreserving_eval (μ:=fun _ : Fin b => P) (Fin.castLE h j)).map_eq

def blockAt {a : ℕ} {A : Type} (d : A) (x : Fin a → A) (j : ℕ) : A :=
  if hj : j < a then x ⟨j,hj⟩ else d

theorem blockAt_below {a : ℕ} {A : Type} (d : A) (x : Fin a → A) (j : Fin a) :
    blockAt d x j = x j := by simp [blockAt,j.isLt]

variable {N m : ℕ} (c : ScreenReadPlan N m)

def rawScanConfig (coins : c.screenSeed.space) (pairs : Fin c.pairs → ℝ × ℝ) :
    UncappedScan c.pairs c.correctionSize where
  opening := rawOpeningTally c.threshold pairs
  retained := c.retained
  candidate := fun upper => c.rawCandidate upper pairs
  coin := fun upper j => c.scanCoin upper j coins
  gateCount := fun upper block v => rawCorrectionCount upper block c.threshold v

theorem rawRunSide_eq_unlimited (α : ℝ) (upper : Bool) (coins : c.screenSeed.space)
    (pairs : Fin c.pairs → ℝ × ℝ) (hSize : 28 ≤ c.pairs+c.pairs)
    (blocks : Fin (c.pairs+c.pairs) → Reports (c.correctionSize-1)) (u : ScanState)
    (h : (c.rawRunSide α upper coins pairs (blockPrefix hSize blocks) u).failed=false) :
    c.rawRunSide α upper coins pairs (blockPrefix hSize blocks) u =
      scan c.retained (rawOpeningTally c.threshold pairs) (c.pairs+c.pairs) c.correctionSize α
        (fun j => (c.rawScanConfig coins pairs).gateCount upper (blockAt (fun _ => 0) blocks j))
        (c.rawCandidate upper pairs) (fun j => c.scanCoin upper j coins) u c.pairs := by
  unfold rawRunSide at h ⊢
  dsimp only at h ⊢
  let O := rawOpeningTally c.threshold pairs
  let b := screenCorrectionBlocks c.pairs m O c.correctionSize
  have hb : b ≤ 28 := min_le_left _ _
  let d := fun j v => (c.rawScanConfig coins pairs).gateCount upper (blockAt (fun _ => 0) blocks j) v
  have he : scan c.retained O b c.correctionSize α (c.rawCappedBlockCount upper (blockPrefix hSize blocks))
      (c.rawCandidate upper pairs) (fun j => c.scanCoin upper j coins) u c.pairs =
      scan c.retained O b c.correctionSize α d
        (c.rawCandidate upper pairs) (fun j => c.scanCoin upper j coins) u c.pairs := by
    apply scan_replace
    · intro _ _
      rfl
    · intro j hj v
      have hj' : j < 28 := hj.trans_le hb
      have hj'' : j < c.pairs+c.pairs := hj'.trans_le hSize
      simp only [rawCappedBlockCount,dite_eq_left hj',blockPrefix,rawScanConfig,d,blockAt,dite_eq_left hj'']
      rfl
  rw [he] at h ⊢
  exact scan_blocks_eq_of_no_failure (hb.trans hSize) α d _ _ _ _ h

end
end V8.RealModel.ScreenReadPlan