import V8Math.BatchFixed

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N m r : ℕ} {ε : ℝ}

def individualRisks (N : ℕ) (ε : ℝ) :=
  {v | ∃ (a : QuerySeed) (δ : (Fin N → ℝ) × a.space → ℝ), Measurable δ ∧
    v = sSup (recordLosses (fun P => copies P N) (fun μ P => InBand μ ε P) a δ)}

theorem individual_bdd (N : ℕ) (ε : ℝ) : BddBelow (individualRisks N ε) := by
  refine ⟨0,?_⟩
  rintro _ ⟨_,_,_,rfl⟩
  apply Real.sSup_nonneg
  rintro _ ⟨_,_,_,_,rfl⟩
  exact integral_nonneg (fun _ => sq_nonneg _)

theorem individual_le_strategy (q : QueryStrategy N m) (ε : ℝ) :
    individualMinimax N ε ≤ q.risk ε := by
  let δ := q.decode ∘ q.policy.transcript ∘ Prod.swap
  have hm : Measurable δ := q.meas.comp (q.policy.transcript_meas.comp measurable_swap)
  have he (μ : ℝ) (P : Measure ℝ) [IsProbabilityMeasure P] :
      (∫ z, (clipLocation (δ z)-μ)^2 ∂(copies P N).prod q.seed.law) = q.loss μ P := by
    rw [q.loss_input]
    exact integral_prod_swap (fun z => (q.output z-μ)^2)
  refine csInf_le (individual_bdd N ε) ⟨q.seed,δ,hm,?_⟩
  unfold QueryStrategy.risk
  apply congrArg sSup
  ext x
  constructor
  · rintro ⟨μ,hu,P,hp,rfl⟩
    let _ := hp.1
    exact ⟨μ,hu,P,hp,(he _ _).symm⟩
  · rintro ⟨μ,hu,P,hp,rfl⟩
    let _ := hp.1
    exact ⟨μ,hu,P,hp,he _ _⟩

theorem individual_le_batch (N m r : ℕ) (ε : ℝ) :
    individualMinimax N ε ≤ batchMinimax N m r ε :=
  batch_lower (fun q _ => individual_le_strategy q _)

def readIndividually (a : QuerySeed) {δ : (Fin N → ℝ) × a.space → ℝ}
    (h : Measurable δ) : QueryStrategy N N where
  seed := a
  policy := ⟨fun _ => unitRow,measurable_const,fun _ _ _ _ _ => rfl⟩
  decode := δ ∘ Prod.swap
  meas := h.comp measurable_swap

theorem readIndividually_subset (a : QuerySeed) {δ : (Fin N → ℝ) × a.space → ℝ}
    (h : Measurable δ) : (readIndividually a h).Subsets := by
  intro _ i j
  change unitRow i j = 0 ∨ unitRow i j = 1
  simp [unitRow]
  exact or_iff_not_imp_left.mpr (fun h => of_not_not h)

theorem readIndividually_output (a : QuerySeed) {δ : (Fin N → ℝ) × a.space → ℝ}
    (h : Measurable δ) (z : a.space × (Fin N → ℝ)) :
    (readIndividually a h).output z = clipLocation (δ z.swap) := by
  have he : (readIndividually a h).policy.record z = z.2 := by
    funext i
    exact ((readIndividually a h).policy.record_eq z i).trans (rowRead_unit i z.2)
  change clipLocation (δ ((readIndividually a h).policy.record z,z.1)) = _
  rw [he]
  rfl

theorem individual_subset (N : ℕ) (ε : ℝ) :
    subsetMinimax N N 1 ε ≤ individualMinimax N ε := by
  change _ ≤ sInf (individualRisks N ε)
  refine le_csInf ⟨_,noSeed,fun _ => 0,measurable_const,rfl⟩ ?_
  rintro _ ⟨a,δ,h,rfl⟩
  have hq : (readIndividually a h).Fits 1 := ⟨BatchCalendar.fixed _ (fun _ _ => rfl)⟩
  apply (subset_le hq (readIndividually_subset _ h) ε).trans_eq
  have he (μ : ℝ) (P : Measure ℝ) [IsProbabilityMeasure P] :
      (readIndividually a h).loss μ P =
      ∫ z, (clipLocation (δ z)-μ)^2 ∂(copies P N).prod a.law := by
    rw [QueryStrategy.loss_input]
    refine Eq.trans ?_ (integral_prod_swap (μ := copies P N) (ν := a.law)
      (fun z => (clipLocation (δ z)-μ)^2))
    exact integral_congr_ae (ae_of_all _ fun z => congrArg (fun x => (x-μ)^2)
      (readIndividually_output a h z))
  unfold QueryStrategy.risk
  apply congrArg sSup
  ext x
  constructor
  · rintro ⟨μ,hu,P,hp,rfl⟩
    let _ := hp.1
    exact ⟨μ,hu,P,hp,he _ _⟩
  · rintro ⟨μ,hu,P,hp,rfl⟩
    let _ := hp.1
    exact ⟨μ,hu,P,hp,(he _ _).symm⟩

theorem fixed_individual (N : ℕ) (ε : ℝ) : fixedMinimax N N ε = individualMinimax N ε := by
  rw [← batch_fixed]
  exact le_antisymm ((batch_le_subset _ _ _ _).trans (individual_subset _ _))
    (individual_le_batch _ _ _ _)

end
end V8.RealModel
