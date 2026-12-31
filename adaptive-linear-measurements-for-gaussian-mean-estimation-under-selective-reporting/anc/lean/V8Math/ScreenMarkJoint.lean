import V8Math.ScreenMarkPair
import V8Math.RankEntropy

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

abbrev MarkBlock (n : ℕ) := Reports n × ℝ
abbrev TwoMarkSample (n : ℕ) := (ℝ × ℝ) × (MarkBlock n × MarkBlock n)

def markedPairInput (P : Measure ℝ) (n : ℕ) : Measure (TwoMarkSample n) :=
  (P.prod P).prod (((copies P n).prod uniformCoin).prod ((copies P n).prod uniformCoin))

instance markedPairInput_probability (P : Measure ℝ) (n : ℕ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (markedPairInput P n) := by unfold markedPairInput; infer_instance

def firstMark {n : ℕ} (v : TwoMarkSample n) : MarkSample n := (v.1,v.2.1)
def secondMark {n : ℕ} (v : TwoMarkSample n) : MarkSample n := (v.1,v.2.2)

theorem firstMark_law (P : Measure ℝ) (n : ℕ) [IsProbabilityMeasure P] :
    MeasurePreserving (firstMark (n:=n)) (markedPairInput P n) (markInputLaw P n) :=
  (MeasurePreserving.id _).prod measurePreserving_fst

theorem secondMark_law (P : Measure ℝ) (n : ℕ) [IsProbabilityMeasure P] :
    MeasurePreserving (secondMark (n:=n)) (markedPairInput P n) (markInputLaw P n) :=
  (MeasurePreserving.id _).prod measurePreserving_snd

def reflectMark {n : ℕ} (v : MarkSample n) : MarkSample n :=
  ((-v.1.1,-v.1.2),(fun j => -(v.2.1 j),v.2.2))

theorem reflectMark_law (P : Measure ℝ) (n : ℕ) [IsProbabilityMeasure P] :
    MeasurePreserving (reflectMark (n:=n)) (markInputLaw P n)
      (markInputLaw (P.map fun x => -x) n) := by
  let Q := P.map fun x : ℝ => -x
  have hNeg : MeasurePreserving (fun x : ℝ => -x) P Q := ⟨measurable_id.neg,rfl⟩
  exact (hNeg.prod hNeg).prod
    ((measurePreserving_pi (fun _ : Fin n => P) (fun _ => Q) (f := fun _ x => -x) (fun _ => hNeg)).prod
      (MeasurePreserving.id _))

def boundedMark (B : ℝ) (x : ℝ) := max 0 (min B x)

theorem boundedMark_meas (B : ℝ) : Measurable (boundedMark B) :=
  measurable_const.max (measurable_const.min measurable_id)

theorem boundedMark_range {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : boundedMark B x ∈ Icc 0 B :=
  ⟨le_max_left _ _,max_le hB (min_le_left _ _)⟩

theorem boundedMark_survival {B y x : ℝ} (hy : 0 ≤ y) (hy' : y < B) :
    y < boundedMark B x ↔ y < x := by simp [boundedMark,not_lt.mpr hy,hy']

def markedPair (n : ℕ) (α c B : ℝ) (v : TwoMarkSample n) : ℝ × ℝ :=
  (boundedMark B (markedMaximum n α c (firstMark v)),
    boundedMark B (markedMaximum n α c (reflectMark (secondMark v))))

theorem markedPair_meas (P : Measure ℝ) (n : ℕ) [IsProbabilityMeasure P]
    (α c B : ℝ) : Measurable (markedPair n α c B) :=
  ((boundedMark_meas B).comp ((markedMaximum_meas n α c).comp (firstMark_law P n).measurable)).prodMk
    ((boundedMark_meas B).comp ((markedMaximum_meas n α c).comp
      ((reflectMark_law P n).measurable.comp (secondMark_law P n).measurable)))

def markedPairOutput (P : Measure ℝ) (n : ℕ) (α c B : ℝ) : Measure (ℝ × ℝ) :=
  (markedPairInput P n).map (markedPair n α c B)

def markMarginal (P : Measure ℝ) (n : ℕ) (α c B : ℝ) : Measure ℝ :=
  (markInputLaw P n).map (boundedMark B ∘ markedMaximum n α c)

theorem markMarginal_probability (P : Measure ℝ) (n : ℕ) [IsProbabilityMeasure P]
    (α c B : ℝ) : IsProbabilityMeasure (markMarginal P n α c B) := by
  have : IsProbabilityMeasure (markInputLaw P n) := by unfold markInputLaw; infer_instance
  unfold markMarginal
  exact (Measure.isProbabilityMeasure_map_iff
    ((boundedMark_meas B).comp (markedMaximum_meas n α c)).aemeasurable).mpr inferInstance

theorem markMarginal_support (P : Measure ℝ) (n : ℕ) [IsProbabilityMeasure P]
    (α c : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᵐ x ∂markMarginal P n α c B, x ∈ Icc 0 B := by
  unfold markMarginal
  exact ae_map_iff (((boundedMark_meas B).comp (markedMaximum_meas n α c)).aemeasurable)
    measurableSet_Icc |>.mpr (ae_of_all _ fun _ => boundedMark_range hB _)

theorem markMarginal_tail (P : Measure ℝ) (n : ℕ) [IsProbabilityMeasure P]
    (α c : ℝ) {B y : ℝ} (hy : 0 ≤ y) (hY : y < B) :
    (markMarginal P n α c B).real (Ioi y) =
      (markInputLaw P n).real {v | y < markedMaximum n α c v} := by
  have h : (boundedMark B ∘ markedMaximum n α c) ⁻¹' Ioi y =
      {v | y < markedMaximum n α c v} := by
    ext v
    exact boundedMark_survival hy hY
  rw [markMarginal,measureReal_def,Measure.map_apply
    ((boundedMark_meas B).comp (markedMaximum_meas n α c)) measurableSet_Ioi,h,measureReal_def]

theorem markedPair_first (P : Measure ℝ) (n : ℕ) [IsProbabilityMeasure P] (α c B : ℝ) :
    MeasurePreserving Prod.fst (markedPairOutput P n α c B) (markMarginal P n α c B) := by
  refine ⟨measurable_fst,?_⟩
  rw [markedPairOutput,Measure.map_map measurable_fst (markedPair_meas P n α c B),
    markMarginal,← (firstMark_law P n).map_eq,Measure.map_map
      ((boundedMark_meas B).comp (markedMaximum_meas n α c)) (firstMark_law P n).measurable]
  rfl

theorem markedPair_second (P : Measure ℝ) (n : ℕ) [IsProbabilityMeasure P] (α c B : ℝ) :
    MeasurePreserving Prod.snd (markedPairOutput P n α c B)
      (markMarginal (P.map fun x => -x) n α c B) := by
  let e := (reflectMark_law P n).comp (secondMark_law P n)
  refine ⟨measurable_snd,?_⟩
  rw [markedPairOutput,Measure.map_map measurable_snd (markedPair_meas P n α c B),
    markMarginal,← e.map_eq,Measure.map_map
      ((boundedMark_meas B).comp (markedMaximum_meas n α c)) e.measurable]
  rfl

end ScreenGrid
end
end V8.RealModel