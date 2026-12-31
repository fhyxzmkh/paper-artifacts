import V8Math.CapGeometry
import V8Math.Coins

open MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace V8.RealModel
noncomputable section

variable {ι κ S : Type} [Fintype ι] [MeasurableSpace S]

/-- A seed is independent of the sample. Its distribution and measurable
    space are parameters of the design, never of the data law. -/
structure QuerySeed where
  space : Type
  measurableSpace : MeasurableSpace space
  law : @Measure space measurableSpace
  prob : @IsProbabilityMeasure space measurableSpace law

attribute [instance] QuerySeed.measurableSpace QuerySeed.prob

def noSeed : QuerySeed := ⟨Unit, inferInstance, Measure.dirac (), inferInstance⟩

/-- There is one slot per answer. Every slot is either queried in the first
    batch, or available for the second batch, or unused (both rows zero).
    The first-batch allocation may depend on the seed. The update can use
    the seed and all first answers. The decoder sees both lists and the seed. -/
structure LinearPlan (ι κ S : Type) [MeasurableSpace S] where
  first : S → κ → ι → ℝ
  next : S × (κ → ℝ) → κ → ι → ℝ
  decode : S × (κ → ℝ) × (κ → ℝ) → ℝ
  mfirst : ∀ j i, Measurable (fun s => first s j i)
  mnext : ∀ j i, Measurable (fun z => next z j i)
  mdecode : Measurable decode
  budget : ∀ s j, first s j = 0 ∨ ∀ a, next (s,a) j = 0

def pilotAnswers (d : LinearPlan ι κ S) (z : S × (ι → ℝ)) (j : κ) : ℝ :=
  rowRead (d.first z.1 j) z.2

def nextRows (d : LinearPlan ι κ S) (z : S × (ι → ℝ)) : κ → ι → ℝ :=
  d.next (z.1,pilotAnswers d z)

def realizedRows (d : LinearPlan ι κ S) (z : S × (ι → ℝ)) (j : κ) (i : ι) : ℝ :=
  d.first z.1 j i + nextRows d z j i

def secondAnswers (d : LinearPlan ι κ S) (z : S × (ι → ℝ)) (j : κ) : ℝ :=
  rowRead (nextRows d z j) z.2

def clipLocation (x : ℝ) : ℝ := max (-1) (min x 1)

def planOutput (d : LinearPlan ι κ S) (z : S × (ι → ℝ)) : ℝ :=
  clipLocation (d.decode (z.1, pilotAnswers d z, secondAnswers d z))

theorem realized_slot (d : LinearPlan ι κ S) (z : S × (ι → ℝ)) (j : κ) :
    (d.first z.1 j = 0 ∧ realizedRows d z j = nextRows d z j) ∨
    (nextRows d z j = 0 ∧ realizedRows d z j = d.first z.1 j) := by
  rcases d.budget z.1 j with h|h
  · exact Or.inl ⟨h,funext fun i => by simp [realizedRows,h]⟩
  · have e : nextRows d z j = 0 := h _
    exact Or.inr ⟨e,funext fun i => by simp [realizedRows,e]⟩

theorem pilotAnswers_meas (d : LinearPlan ι κ S) : Measurable (pilotAnswers d) := by
  apply Measurable.of_eval
  intro j
  apply Finset.measurable_sum
  intro i _
  exact ((d.mfirst j i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)

theorem secondAnswers_meas (d : LinearPlan ι κ S) : Measurable (secondAnswers d) := by
  apply Measurable.of_eval
  intro j
  apply Finset.measurable_sum
  intro i _
  exact ((d.mnext j i).comp (measurable_fst.prodMk (pilotAnswers_meas d))).mul
    ((measurable_pi_apply i).comp measurable_snd)

theorem planOutput_meas (d : LinearPlan ι κ S) : Measurable (planOutput d) := by
  have hm := d.mdecode.comp (measurable_fst.prodMk
    ((pilotAnswers_meas d).prodMk (secondAnswers_meas d)))
  exact measurable_const.max (hm.min measurable_const)

theorem clipLocation_mem (x : ℝ) : clipLocation x ∈ Icc (-1:ℝ) 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem clipLocation_sq {μ : ℝ} (hμ : μ ∈ Icc (-1:ℝ) 1) (x : ℝ) :
    (clipLocation x - μ)^2 ≤ (x - μ)^2 := by
  rcases le_total x (-1) with h|h
  · rw [clipLocation,max_eq_left ((min_le_left _ _).trans h)]
    nlinarith [hμ.1]
  rcases le_total x 1 with k|k
  · rw [clipLocation,min_eq_left k,max_eq_right h]
  rw [clipLocation,min_eq_right k,max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
  nlinarith [hμ.2]

theorem planLoss_bound (d : LinearPlan ι κ S) {μ : ℝ} (hμ : μ ∈ Icc (-1:ℝ) 1)
    (z : S × (ι → ℝ)) : (planOutput d z - μ)^2 ≤ 4 := by
  have h : planOutput d z ∈ Icc (-1:ℝ) 1 := clipLocation_mem _
  nlinarith [h.1,h.2,hμ.1,hμ.2]

/-- Input data are i.i.d. reports, independent of the seed. -/
def planLaw (ι : Type) [Fintype ι] (seed : QuerySeed) (p : Measure ℝ) :=
  seed.law.prod (Measure.pi (fun _ : ι => p))

instance planLaw_probability (ι : Type) [Fintype ι] (seed : QuerySeed)
    (p : Measure ℝ) [IsProbabilityMeasure p] : IsProbabilityMeasure (planLaw ι seed p) := by
  unfold planLaw
  infer_instance

theorem planLoss_integrable (seed : QuerySeed) (d : LinearPlan ι κ seed.space)
    {μ : ℝ} (hμ : μ ∈ Icc (-1:ℝ) 1) (p : Measure ℝ) [IsProbabilityMeasure p] :
    Integrable (fun z => (planOutput d z - μ)^2) (planLaw ι seed p) := by
  have hm : Measurable (fun z => (planOutput d z - μ)^2) :=
    ((planOutput_meas d).sub measurable_const).pow_const _
  apply Integrable.of_bound hm.aestronglyMeasurable 4
  exact ae_of_all _ fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact planLoss_bound d hμ z

def planLosses (seed : QuerySeed) (d : LinearPlan ι κ seed.space) (ε : ℝ) : Set ℝ :=
  {x | ∃ μ ∈ Icc (-1:ℝ) 1, ∃ p : Measure ℝ, InBand μ ε p ∧
       x = ∫ z, (planOutput d z - μ)^2 ∂planLaw ι seed p}

theorem planLosses_nonempty (seed : QuerySeed) (d : LinearPlan ι κ seed.space)
    {ε : ℝ} (he : 0 ≤ ε) : (planLosses seed d ε).Nonempty :=
  ⟨_,0,⟨by norm_num,by norm_num⟩,gaussianReal 0 1,gaussian_in_band 0 he,rfl⟩

theorem planLosses_range (seed : QuerySeed) (d : LinearPlan ι κ seed.space) (ε : ℝ) :
    planLosses seed d ε ⊆ Icc (0:ℝ) 4 := by
  rintro _ ⟨μ,hμ,p,hp,rfl⟩
  let _ : IsProbabilityMeasure p := hp.1
  refine ⟨integral_nonneg fun _ => sq_nonneg _,?_⟩
  have h := integral_mono (planLoss_integrable seed d hμ p) (integrable_const 4)
    (fun z => planLoss_bound d hμ z)
  simpa using h

/-- A path constraint on all the realized rows, with no dependence on the
    unknown law. When feedback is false every row is fixed given the seed. -/
def AllowedPlan (C : (κ → ι → ℝ) → Prop) (feedback : Bool) (d : LinearPlan ι κ S) : Prop :=
  (∀ z, C (realizedRows d z)) ∧
  (feedback = false → ∀ s a, d.next (s,a) = 0)

def planRisks (C : (κ → ι → ℝ) → Prop) (feedback : Bool) (ε : ℝ) : Set ℝ :=
  {r | ∃ (seed : QuerySeed) (d : LinearPlan ι κ seed.space),
       AllowedPlan C feedback d ∧ r = sSup (planLosses seed d ε)}

def linearMinimax (C : (κ → ι → ℝ) → Prop) (feedback : Bool) (ε : ℝ) :=
  sInf (planRisks C feedback ε)

def zeroPlan (ι κ S : Type) [MeasurableSpace S] : LinearPlan ι κ S where
  first := fun _ => 0
  next := fun _ => 0
  decode := fun _ => 0
  mfirst := fun _ _ => measurable_const
  mnext := fun _ _ => measurable_const
  mdecode := measurable_const
  budget := fun _ _ => Or.inl rfl

theorem planRisks_nonempty {C : (κ → ι → ℝ) → Prop} (h : C 0)
    (feedback : Bool) (ε : ℝ) : (planRisks C feedback ε).Nonempty := by
  refine ⟨_,noSeed,zeroPlan ι κ noSeed.space,⟨?_, fun _ _ _ => rfl⟩,rfl⟩
  intro z
  have hzero : realizedRows (zeroPlan ι κ noSeed.space) z = 0 := by
    ext
    simp [realizedRows,zeroPlan,nextRows]
  rwa [hzero]

theorem planRisks_bounded (C : (κ → ι → ℝ) → Prop) (feedback : Bool) (ε : ℝ) :
    BddBelow (planRisks C feedback ε) := by
  refine ⟨0,?_⟩
  rintro _ ⟨seed,d,_,rfl⟩
  exact Real.sSup_nonneg fun _ h => (planLosses_range seed d ε h).1

theorem linearMinimax_le_plan {C : (κ → ι → ℝ) → Prop} {feedback : Bool}
    {seed : QuerySeed} {d : LinearPlan ι κ seed.space} (hd : AllowedPlan C feedback d) (ε : ℝ) :
    linearMinimax C feedback ε ≤ sSup (planLosses seed d ε) :=
  csInf_le (planRisks_bounded C feedback ε) ⟨seed,d,hd,rfl⟩

theorem linearMinimax_le_of_all {C : (κ → ι → ℝ) → Prop} {feedback : Bool}
    {seed : QuerySeed} {d : LinearPlan ι κ seed.space} (hd : AllowedPlan C feedback d)
    {ε U : ℝ} (he : 0 ≤ ε)
    (h : ∀ μ ∈ Icc (-1:ℝ) 1, ∀ p : Measure ℝ, InBand μ ε p →
      (∫ z, (planOutput d z - μ)^2 ∂planLaw ι seed p) ≤ U) :
    linearMinimax C feedback ε ≤ U := by
  apply le_trans (linearMinimax_le_plan (seed := seed) hd ε)
  apply csSup_le (planLosses_nonempty seed d he)
  rintro _ ⟨μ,hμ,p,hp,rfl⟩
  exact h μ hμ p hp

theorem linearMinimax_mono {C D : (κ → ι → ℝ) → Prop} (hD : D 0)
    (h : ∀ a, D a → C a) (fb : Bool) (ε : ℝ) :
    linearMinimax C fb ε ≤ linearMinimax D fb ε := by
  apply le_csInf (planRisks_nonempty hD fb ε)
  rintro _ ⟨s,d,hd,rfl⟩
  exact linearMinimax_le_plan (seed := s) (d := d)
    ⟨fun z => h _ (hd.1 z),hd.2⟩ ε

end
end V8.RealModel
