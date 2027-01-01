import CountPosterior
import ChannelSlice
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 1800000
variable {ι U Y : Type*} [Fintype ι] [MeasurableSpace U] [MeasurableSpace Y]

/-- A value of A is fixed. Labels in Y include the branch, locations,
    widths, steps or segment indices. Their posterior can be arbitrary.
    The local experiment type and tilting bit remain in U. -/
structure PosteriorFrame (ι U Y : Type*) [Fintype ι] [MeasurableSpace U] [MeasurableSpace Y] where
  labels : Measure Y
  prior : Y → ι → Measure U
  c : Y → ι → U → ℕ
  r : Y → ι → ℕ
  post : Kernel Y (ι → U)
  labelsProb : IsProbabilityMeasure labels
  markov : IsMarkovKernel post
  priorProb : ∀ y i, IsProbabilityMeasure (prior y i)
  valid : ∀ᵐ y ∂labels,
    Measure.pi (prior y) (countAtom (c y) (r y)) ≠ 0 ∧
    post y = cond (Measure.pi (prior y)) (countAtom (c y) (r y))
  active : Y → Bool
  T : Y → ι → U → ℝ
  meas : ∀ y i, Measurable (T y i)
  out : AuxWord → Y → ι → ℝ

variable (w : PosteriorFrame ι U Y)

def frameLaw := w.labels ⊗ₘ w.post

theorem frame_probability : IsProbabilityMeasure (frameLaw w) := by
  let _ := w.labelsProb
  let _ := w.markov
  unfold frameLaw
  infer_instance

def centerAt (y : Y) (i : ι) :=
  countMean (w.prior y i) (w.c y i) (w.T y i) (w.r y i)

def baseline (_ : AuxWord) (z : Y × (ι → U)) :=
  if w.active z.1 then 0 else
    ∑ i, (w.T z.1 i (z.2 i)-centerAt w z.1 i)^2

def gapError (m : AuxWord) (z : Y × (ι → U)) :=
  if w.active z.1 then 0 else
    ∑ i, (w.T z.1 i (z.2 i)-w.out m z.1 i)^2

def signalAt (m : AuxWord) (z : Y × (ι → U)) :=
  if w.active z.1 then
    ∑ i, (w.T z.1 i (z.2 i)-centerAt w z.1 i)*w.out m z.1 i
  else 0

def powerAt (m : AuxWord) (z : Y × (ι → U)) :=
  if w.active z.1 then ∑ i, (w.out m z.1 i)^2 else 0

def firstTerm (j : Bool) := if j then signalAt w else baseline w
def secondTerm (j : Bool) := if j then powerAt w else gapError w
def rateA (B l : ℝ) (j : Bool) := if j then l else 2/B^2
def rateB (B b l : ℝ) (j : Bool) := if j then (2*b*l)^2/8 else 2/B^2
def candidate (B b l : ℝ) (j : Bool) :=
  contrast (firstTerm w j) (secondTerm w j) (rateA B l j) (rateB B b l j)

structure FrameBounds (B b : ℝ) : Prop where
  radius : ∀ᵐ y ∂w.labels, ∀ i, ∀ᵐ x ∂w.post y,
    if w.active y then |w.T y i (x i)| ≤ b else |w.T y i (x i) - centerAt w y i| ≤ B/2

theorem counted_mgf (B b l : ℝ) (hB : 0 < B) (h : FrameBounds w B b)
    (j : Bool) (m : AuxWord) :
    ∀ᵐ y ∂w.labels, Integrable (fun x => Real.exp (candidate w B b l j m (y,x))) (w.post y) ∧
      (∫ x, Real.exp (candidate w B b l j m (y,x)) ∂w.post y) ≤ 1 := by
  let _ := w.priorProb
  let _ := w.markov
  filter_upwards [w.valid,h.radius] with y hy hb
  let V := fun i (x : ι → U) => w.T y i (x i)
  have hi : iIndepFun V (w.post y) := by
    rw [hy.2]
    exact tests_after_counts _ _ _ hy.1 (w.T y) (w.meas y)
  have hm (i : ι) : AEMeasurable (V i) (w.post y) :=
    ((w.meas y i).comp (measurable_pi_apply i)).aemeasurable
  have hmean (i : ι) : (∫ x, V i x ∂w.post y) = centerAt w y i := by
    rw [hy.2]
    exact projected_column _ _ _ hy.1 i _ (w.meas y i)
  cases hj : w.active y
  · have hb' (i : ι) : ∀ᵐ x ∂w.post y, |V i x - centerAt w y i| ≤ B/2 := by
      simpa [hj,V] using hb i
    cases j
    · have he := gap_test_mgf univ V (w.out m y) (centerAt w y) B hB hi hm hmean hb'
      simpa only [candidate,contrast,firstTerm,secondTerm,rateA,rateB,baseline,
        gapError,hj,Bool.false_eq_true,ite_false,← sum_sub_distrib,← mul_sub,V] using he
    · simp [candidate,contrast,firstTerm,secondTerm,signalAt,powerAt,hj]
  · have hb' (i : ι) : ∀ᵐ x ∂w.post y, |V i x| ≤ b := by
      simpa [hj,V] using hb i
    cases j
    · simp [candidate,contrast,firstTerm,secondTerm,baseline,gapError,hj]
    · have he := local_test_mgf univ V (w.out m y) b l hi hm hb'
      simp only [hmean] at he
      simpa only [candidate,contrast,firstTerm,secondTerm,rateA,rateB,signalAt,
        powerAt,hj,ite_true,V] using he

theorem frame_mgf (B b l : ℝ) (hB : 0 < B) (h : FrameBounds w B b)
    (j : Bool) (m : AuxWord) (hm : Measurable (candidate w B b l j m)) :
    Integrable (fun z => Real.exp (candidate w B b l j m z)) (frameLaw w) ∧
      (∫ z, Real.exp (candidate w B b l j m z) ∂frameLaw w) ≤ 1 := by
  let _ := w.markov
  let _ := w.labelsProb
  let f := fun z => Real.exp (candidate w B b l j m z)
  have he := counted_mgf w B b l hB h j m
  have hpos (y : Y) (x : ι → U) : 0 ≤ f (y,x) := (Real.exp_pos _).le
  have hi : Integrable (fun y => ∫ x, f (y,x) ∂w.post y) w.labels := by
    apply (integrable_const (μ:=w.labels) (1:ℝ)).mono'
      ((hm.exp.stronglyMeasurable.integral_kernel_prod_right' (κ:=w.post)).aestronglyMeasurable)
    filter_upwards [he] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (hpos y))]
    exact hy.2
  have hfull : Integrable f (frameLaw w) := by
    apply (Measure.integrable_compProd_iff hm.exp.aestronglyMeasurable).2
    refine ⟨he.mono (fun _ hy => hy.1),?_⟩
    simp only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact hi
  refine ⟨hfull,?_⟩
  change (∫ z, f z ∂w.labels ⊗ₘ w.post) ≤ 1
  rw [Measure.integral_compProd hfull]
  simpa using integral_mono_ae hi (integrable_const (1:ℝ)) (he.mono fun _ hy => hy.2)

end Dropout

#print axioms Dropout.frame_probability
#print axioms Dropout.counted_mgf
#print axioms Dropout.frame_mgf
