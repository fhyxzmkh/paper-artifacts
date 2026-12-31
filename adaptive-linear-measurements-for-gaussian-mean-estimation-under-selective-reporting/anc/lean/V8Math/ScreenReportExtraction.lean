import V8Math.ScreenScanDecode
import V8Math.Regroup
import V8Math.TreeReplayBlockLaw

open MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace V8.RealModel.ScreenReadPlan
noncomputable section

variable {N m : ℕ} (c : ScreenReadPlan N m)

private def pairCoordinate (i : Fin c.pairs × Bool) : Fin N :=
  if i.2 then c.left i.1 else c.right i.1

private theorem pairCoordinate_injective : Function.Injective c.pairCoordinate := by
  rintro ⟨i, b⟩ ⟨j, d⟩ h
  have hv := congrArg Fin.val h
  cases b <;> cases d <;>
    simp only [pairCoordinate, Bool.false_eq_true, eq_self, ite_false, ite_true, right, left] at hv
  · change 2*i.val+1 = 2*j.val+1 at hv
    exact Prod.ext (Fin.ext (show i.val = j.val by omega)) rfl
  · omega
  · omega
  · change 2*i.val = 2*j.val at hv
    exact Prod.ext (Fin.ext (show i.val = j.val by omega)) rfl

private theorem pairCoordinate_lt (i : Fin c.pairs × Bool) :
    (c.pairCoordinate i).val < 2*c.pairs := by
  rcases i with ⟨i,b⟩
  have hi := i.isLt
  cases b
  · change 2*i.val+1 < 2*c.pairs
    omega
  · change 2*i.val < 2*c.pairs
    omega

/-- The raw coordinates read by the two-round screen, before any selection. -/
def reportCoordinates :
    ((Fin c.pairs × Bool) ⊕ (Fin 28 × Fin (c.correctionSize-1))) ↪ Fin N where
  toFun := Sum.elim c.pairCoordinate (fun i => c.correction (finProdFinEquiv i))
  inj' := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (c.pairCoordinate_injective h)
    · have hv := congrArg Fin.val h
      change (c.pairCoordinate i).val = 2*c.pairs + (finProdFinEquiv j).val at hv
      have hi := c.pairCoordinate_lt i
      omega
    · have hv := congrArg Fin.val h
      change 2*c.pairs + (finProdFinEquiv i).val = (c.pairCoordinate j).val at hv
      have hj := c.pairCoordinate_lt j
      omega
    · apply congrArg Sum.inr
      apply finProdFinEquiv.injective
      apply Fin.ext
      have hv := congrArg Fin.val h
      change 2*c.pairs + (finProdFinEquiv i).val = 2*c.pairs + (finProdFinEquiv j).val at hv
      omega

def pairReports (y : Reports N) (i : Fin c.pairs) : ℝ × ℝ :=
  (y (c.left i), y (c.right i))

def correctionBlocks (y : Reports N) (b : Fin 28) : Reports (c.correctionSize-1) :=
  fun j => y (c.correction (finProdFinEquiv (b,j)))

abbrev pairReportLaw (P : Measure ℝ) : Measure (Fin c.pairs → ℝ × ℝ) :=
  copies (P.prod P) c.pairs

abbrev correctionBlockLaw (P : Measure ℝ) : Measure (Fin 28 → Reports (c.correctionSize-1)) :=
  copies (copies P (c.correctionSize-1)) 28

/-- Both arrays are extracted from one raw sample and have their joint product law. -/
theorem rawReportExtraction_law (P : Measure ℝ) [IsProbabilityMeasure P] :
    MeasurePreserving (fun y => (c.pairReports y,c.correctionBlocks y)) (copies P N)
      ((c.pairReportLaw P).prod (c.correctionBlockLaw P)) := by
  let I := Fin c.pairs × Bool
  let J := Fin 28 × Fin (c.correctionSize-1)
  have hsplit := measurePreserving_sumPiEquivProdPi (X := fun _ : I ⊕ J => ℝ) (fun _ => P)
  have hcurry := (curry_law (Fin c.pairs) Bool P).prod
    (curry_law (Fin 28) (Fin (c.correctionSize-1)) P)
  have hpair := measurePreserving_pi (fun _ : Fin c.pairs => (Measure.pi fun _ : Bool => P))
    (fun _ => P.prod P) (f := fun _ => boolPair) (fun _ => boolPair_law P)
  have hleft := (hpair.prod (MeasurePreserving.id (c.correctionBlockLaw P))).comp (hcurry.comp hsplit)
  exact hleft.comp
    (TreeSearchParameters.restrict_coordinate_law (fun _ : Fin N => P) c.reportCoordinates)

/-- The seed remains independent of the two extracted arrays. -/
theorem seededReportExtraction_law {S : Type} [MeasurableSpace S]
    (seed : Measure S) [SFinite seed] (P : Measure ℝ) [IsProbabilityMeasure P] :
    MeasurePreserving (fun w : S × Reports N => (w.1,c.pairReports w.2,c.correctionBlocks w.2))
      (seed.prod (copies P N)) (seed.prod ((c.pairReportLaw P).prod (c.correctionBlockLaw P))) :=
  (MeasurePreserving.id seed).prod (c.rawReportExtraction_law P)

theorem pairReports_law (P : Measure ℝ) [IsProbabilityMeasure P] :
    MeasurePreserving c.pairReports (copies P N) (c.pairReportLaw P) :=
  measurePreserving_fst.comp (c.rawReportExtraction_law P)

theorem correctionSlot_eq (b : Fin 28) (j : Fin (c.correctionSize-1)) :
    c.correctionSlot b j = Fin.natAdd c.pairs (finProdFinEquiv (b,j)) := by
  apply Fin.ext
  change c.pairs + (b.val*(c.correctionSize-1)+j.val) =
    c.pairs + (j.val+(c.correctionSize-1)*b.val)
  ac_rfl

theorem record_correctionBlock {S : Type} [MeasurableSpace S] (w : S × Reports N)
    (b : Fin 28) (j : Fin (c.correctionSize-1))
    (h : c.secondMask (c.record w) (c.correctionSlot b j) = true) :
    c.selectedRead (c.record w) (c.correctionSlot b j) = c.correctionBlocks w.2 b j := by
  rw [c.correctionSlot_eq b j] at h ⊢
  exact c.record_correction w (finProdFinEquiv (b,j)) h


theorem record_pairReports {S : Type} [MeasurableSpace S] (w : S × Reports N)
    (hopen : c.retained ≤ c.openingCount (c.record w) ∧
      c.openingCount (c.record w) ≤ m-c.pairs)
    (i : Fin c.pairs) (hi : c.qualified (c.record w) i = true) :
    (c.leftValue (c.record w) i,c.rightValue (c.record w) i) = c.pairReports w.2 i := by
  have hm : c.secondMask (c.record w) (Fin.castAdd (28*(c.correctionSize-1)) i) = true := by
    have h0 : c.retained ≤ slotCount (c.qualified (c.record w)) ∧
        slotCount (c.qualified (c.record w)) ≤ m-c.pairs := hopen
    simp only [secondMask, secondMaskFromQualification, ite_eq_left h0, Fin.addCases_left, hi]
  exact Prod.ext (c.record_left_recovered w i hm) (c.record_right_recovered w i hm)

/-- For every block used by the screen, replay computes its count on the extracted raw reports. -/
theorem record_blockCount_eq {S : Type} [MeasurableSpace S] (w : S × Reports N)
    (hopen : c.retained ≤ c.openingCount (c.record w) ∧
      c.openingCount (c.record w) ≤ m-c.pairs)
    (upper : Bool) (b : Fin 28) (hb : b.val < c.blocksAvailable (c.record w)) (v : ℝ) :
    c.blockCount upper b.val (c.record w) v =
      ∑ j : Fin (c.correctionSize-1),
        if upper then
          if c.correctionBlocks w.2 b j < v-c.threshold then 1 else 0
        else
          if v+c.threshold < c.correctionBlocks w.2 b j then 1 else 0 := by
  rw [blockCount, dite_eq_left b.isLt]
  apply Finset.sum_congr rfl
  intro j _
  have hj : (finProdFinEquiv (b,j)).val <
      c.blocksAvailable (c.record w)*(c.correctionSize-1) := calc
    _ = b.val*(c.correctionSize-1)+j.val := by
      change j.val+(c.correctionSize-1)*b.val = _
      ac_rfl
    _ < b.val*(c.correctionSize-1)+(c.correctionSize-1) :=
      Nat.add_lt_add_left j.isLt _
    _ = (b.val+1)*(c.correctionSize-1) := by rw [Nat.add_mul, one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb)
  have hm : c.secondMask (c.record w) (c.correctionSlot b j) = true := by
    have h0 : c.retained ≤ slotCount (c.qualified (c.record w)) ∧
        slotCount (c.qualified (c.record w)) ≤ m-c.pairs := hopen
    rw [c.correctionSlot_eq]
    simp only [secondMask, secondMaskFromQualification, ite_eq_left h0, Fin.addCases_right]
    exact decide_eq_true hj
  rw [c.record_correctionBlock w b j hm]

end
end V8.RealModel.ScreenReadPlan
