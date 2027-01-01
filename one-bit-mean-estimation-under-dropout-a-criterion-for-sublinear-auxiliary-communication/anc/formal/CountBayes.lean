import FrameScores
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Dropout
set_option maxHeartbeats 1800000
variable {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
    (μ : Measure Y) [IsProbabilityMeasure μ] (K : Kernel Y Ω) [IsMarkovKernel K]
    {E : Set (Y × Ω)} (hE : MeasurableSet E)

/-- At impossible labels keep the original law to get a Markov kernel everywhere. -/
def updated (hE : MeasurableSet E) : Kernel Y Ω where
  toFun y := if K y (Prod.mk y ⁻¹' E) = 0 then K y else cond (K y) (Prod.mk y ⁻¹' E)
  measurable' := by
    have hm := Kernel.measurable_kernel_prodMk_left (κ:=K) hE
    refine Measurable.ite (measurableSet_eq_fun hm measurable_const) K.measurable ?_
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [fun y => cond_apply (hE.preimage (measurable_const.prodMk measurable_id) :
      MeasurableSet (Prod.mk y ⁻¹' E)) (K y) s]
    have hi := Kernel.measurable_kernel_prodMk_left (κ:=K) (hE.inter (hs.preimage measurable_snd))
    exact hm.inv.mul hi

theorem updated_markov (hE : MeasurableSet E) : IsMarkovKernel (updated K hE) := by
  constructor
  intro y
  change IsProbabilityMeasure (if K y (Prod.mk y ⁻¹' E) = 0 then K y else
    cond (K y) (Prod.mk y ⁻¹' E))
  split
  · infer_instance
  · exact cond_isProbabilityMeasure (by assumption)

def reweight (E : Set (Y × Ω)) :=
  μ.withDensity (fun y => ((μ ⊗ₘ K) E)⁻¹ * K y (Prod.mk y ⁻¹' E))

theorem reweight_probability (hE : MeasurableSet E) (hp : (μ ⊗ₘ K) E ≠ 0) :
    IsProbabilityMeasure (reweight μ K E) := by
  constructor
  unfold reweight
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hE),
    ← Measure.compProd_apply hE, ENNReal.inv_mul_cancel hp (measure_ne_top _ _)]

omit [IsProbabilityMeasure μ] in
theorem reweight_valid (hE : MeasurableSet E) :
    ∀ᵐ y ∂reweight μ K E, K y (Prod.mk y ⁻¹' E) ≠ 0 ∧
      updated K hE y = cond (K y) (Prod.mk y ⁻¹' E) := by
  unfold reweight
  apply (ae_withDensity_iff (measurable_const.mul
    (Kernel.measurable_kernel_prodMk_left (κ:=K) hE))).2
  filter_upwards with y h
  have hn := right_ne_zero_of_mul h
  exact ⟨hn,ite_eq_right hn⟩

theorem update_identity (hE : MeasurableSet E) (hp : (μ ⊗ₘ K) E ≠ 0) :
    cond (μ ⊗ₘ K) E = reweight μ K E ⊗ₘ updated K hE := by
  let _ := reweight_probability μ K hE hp
  let _ := updated_markov K hE
  ext s hs
  rw [cond_apply hE,Measure.compProd_apply (hE.inter hs),Measure.compProd_apply hs]
  unfold reweight
  rw [lintegral_withDensity_eq_lintegral_mul μ (f:=fun y => ((μ ⊗ₘ K) E)⁻¹ * K y (Prod.mk y ⁻¹' E)) (measurable_const.mul
    (Kernel.measurable_kernel_prodMk_left (κ:=K) hE))
    (Kernel.measurable_kernel_prodMk_left (κ:=updated K hE) hs),
    ← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left (κ:=K) (hE.inter hs))]
  apply lintegral_congr
  intro y
  simp only [Pi.mul_apply, Set.preimage_inter]
  rw [mul_assoc]
  by_cases hz : K y (Prod.mk y ⁻¹' E) = 0
  · rw [measure_mono_null Set.inter_subset_left hz,hz,zero_mul]
  have hu : updated K hE y = cond (K y) (Prod.mk y ⁻¹' E) := ite_eq_right hz
  rw [hu,cond_apply (s := Prod.mk y ⁻¹' E) (hE.preimage (measurable_const.prodMk measurable_id)),← mul_assoc
    (K y (Prod.mk y ⁻¹' E)), ENNReal.mul_inv_cancel hz (measure_ne_top _ _), one_mul]


variable {ι U : Type*} [Fintype ι] [MeasurableSpace U]

/-- Given the design and roster, the observed counts select the event
    specified by c and r. Local count offsets can depend on the label. -/
structure BeforeCounts (ι U Y : Type*) [Fintype ι] [MeasurableSpace U] [MeasurableSpace Y] where
  labels : Measure Y
  labelsProb : IsProbabilityMeasure labels
  K : Kernel Y (ι → U)
  markov : IsMarkovKernel K
  prior : Y → ι → Measure U
  priorProb : ∀ y i, IsProbabilityMeasure (prior y i)
  product : ∀ y, K y = Measure.pi (prior y)
  c : Y → ι → U → ℕ
  r : Y → ι → ℕ
  observed : Set (Y × (ι → U))
  obsMeas : MeasurableSet observed
  obsPos : (labels ⊗ₘ K) observed ≠ 0
  obsEq : ∀ y, Prod.mk y ⁻¹' observed = countAtom (c y) (r y)
  active : Y → Bool
  T : Y → ι → U → ℝ
  meas : ∀ y i, Measurable (T y i)
  out : AuxWord → Y → ι → ℝ

variable (a : BeforeCounts ι U Y)

def afterCounts : PosteriorFrame ι U Y := by
  let _ := a.markov
  let _ := a.labelsProb
  exact {
    labels := reweight a.labels a.K a.observed
    prior := a.prior
    c := a.c
    r := a.r
    post := updated a.K a.obsMeas
    labelsProb := reweight_probability a.labels a.K a.obsMeas a.obsPos
    markov := updated_markov a.K a.obsMeas
    priorProb := a.priorProb
    valid := by
      filter_upwards [reweight_valid a.labels a.K a.obsMeas] with y hy
      rw [a.product y,a.obsEq y] at hy
      exact hy
    active := a.active
    T := a.T
    meas := a.meas
    out := a.out }

theorem afterCounts_law :
    frameLaw (afterCounts a) = cond (a.labels ⊗ₘ a.K) a.observed := by
  let _ := a.markov
  let _ := a.labelsProb
  exact (update_identity a.labels a.K a.obsMeas a.obsPos).symm

end Dropout

#print axioms Dropout.updated_markov
#print axioms Dropout.reweight_probability
#print axioms Dropout.reweight_valid
#print axioms Dropout.update_identity
#print axioms Dropout.afterCounts_law
