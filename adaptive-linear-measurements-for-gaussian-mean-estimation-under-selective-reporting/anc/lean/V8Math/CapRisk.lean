import V8Math.CapIdentity

open MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace V8.RealModel
noncomputable section

/-- The distribution of the n pilot reports and the 48 reports in groups. -/
def siteLaw (n : ℕ) (p : Measure ℝ) := Measure.pi (fun _ : CapSite n => p)

instance siteLaw_probability (n : ℕ) (p : Measure ℝ) [IsProbabilityMeasure p] :
    IsProbabilityMeasure (siteLaw n p) := by unfold siteLaw; infer_instance

def clippedSiteMSE (n : ℕ) (ε μ : ℝ) (p : Measure ℝ) :=
  ∫ y, (clipLocation (capStatistic ε y) - μ)^2 ∂siteLaw n p

def cappedFixed (n k : ℕ) (ε : ℝ) :=
  linearMinimax (HalfCap (ι := CapSite n) (κ := Fin k)) false ε

def cappedTwo17 (n : ℕ) (ε : ℝ) :=
  linearMinimax (HalfCap (ι := CapSite n) (κ := CapSlot)) true ε

def pairFixed {n : ℕ} (f : Fin n → Fin n) (k : ℕ) (ε : ℝ) :=
  linearMinimax (WithinPairs (κ := Fin k) (groupMate f)) false ε

def pairTwo17 {n : ℕ} (f : Fin n → Fin n) (ε : ℝ) :=
  linearMinimax (WithinPairs (κ := CapSlot) (groupMate f)) true ε

theorem halfCap_zero (ι κ : Type) [Fintype ι] [Fintype κ] :
    HalfCap (0 : κ → ι → ℝ) := by
  intro w i
  simp [rowMix]

theorem cappedFixed_le_pairFixed {n : ℕ} {f : Fin n → Fin n}
    (hf : ∀ i, f i ≠ i) (k : ℕ) (ε : ℝ) :
    cappedFixed n k ε ≤ pairFixed f k ε :=
  linearMinimax_mono (fun _ _ => rfl)
    (fun _ h => withinPairs_halfCap (groupMate_free hf) h) false ε

theorem capProcedure_loss (seed : QuerySeed) (n : ℕ) (ε μ : ℝ) (p : Measure ℝ)
    [IsProbabilityMeasure p] :
    (∫ z, (planOutput (capProcedure n ε seed.space) z - μ)^2 ∂planLaw _ seed p) =
    clippedSiteMSE n ε μ p := by
  simp_rw [capProcedure_output]
  unfold planLaw clippedSiteMSE siteLaw
  rw [integral_fun_snd (fun y : CapSite n → ℝ => (clipLocation (capStatistic ε y) - μ)^2),
    probReal_univ,one_smul]

def capProcedureWorst (n : ℕ) (ε : ℝ) :=
  sSup {x | ∃ μ ∈ Icc (-1:ℝ) 1, ∃ p : Measure ℝ, InBand μ ε p ∧ x = clippedSiteMSE n ε μ p}

theorem capProcedure_worst (seed : QuerySeed) (n : ℕ) (ε : ℝ) :
    sSup (planLosses seed (capProcedure n ε seed.space) ε) = capProcedureWorst n ε := by
  unfold capProcedureWorst
  congr 1
  ext x
  constructor
  · rintro ⟨μ,hμ,p,hp,e⟩
    let _ : IsProbabilityMeasure p := hp.1
    exact ⟨μ,hμ,p,hp,e.trans (capProcedure_loss seed n ε μ p)⟩
  · rintro ⟨μ,hμ,p,hp,e⟩
    let _ : IsProbabilityMeasure p := hp.1
    exact ⟨μ,hμ,p,hp,e.trans (capProcedure_loss seed n ε μ p).symm⟩

theorem cappedTwo17_le_procedure {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) :
    cappedTwo17 n ε ≤ capProcedureWorst n ε := by
  rw [← capProcedure_worst noSeed]
  exact linearMinimax_le_plan (seed := noSeed) (capProcedure_allowed hn ε) ε

theorem pairTwo17_le_procedure {n : ℕ} (f : Fin n → Fin n) (ε : ℝ) :
    pairTwo17 f ε ≤ capProcedureWorst n ε := by
  rw [← capProcedure_worst noSeed]
  exact linearMinimax_le_plan (seed := noSeed) (d := capProcedure n ε noSeed.space)
    ⟨capProcedure_pairs f ε, by simp⟩ ε

theorem capRequirements (n k : ℕ) (ε : ℝ) :
    Fintype.card (CapSite n) = n + 48 ∧ Fintype.card CapSlot = 17 ∧
    (2 ≤ n → cappedTwo17 n ε ≤ capProcedureWorst n ε) ∧
    (∀ f : Fin n → Fin n, (∀ i, f i ≠ i) →
      cappedFixed n k ε ≤ pairFixed f k ε ∧ pairTwo17 f ε ≤ capProcedureWorst n ε) :=
  ⟨cap_card_site _,cap_card_slot,fun hn => cappedTwo17_le_procedure hn ε,
    fun f hf => ⟨cappedFixed_le_pairFixed hf k ε,pairTwo17_le_procedure f ε⟩⟩

/-- Direct lower-bound rule for a common prior. A single average can be
    bounded before taking the infimum over randomized fixed measurements. -/
theorem cap_fixed_prior {n k : ℕ} {ε L : ℝ} {Ω : Type} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (μ : Ω → ℝ) (P : Ω → Measure ℝ)
    (hμ : ∀ᵐ ω ∂ν, μ ω ∈ Icc (-1:ℝ) 1)
    (hP : ∀ᵐ ω ∂ν, InBand (μ ω) ε (P ω))
    (h : ∀ (seed : QuerySeed) (d : LinearPlan (CapSite n) (Fin k) seed.space),
      AllowedPlan HalfCap false d →
      let loss := fun ω => ∫ z, (planOutput d z - μ ω)^2 ∂planLaw _ seed (P ω)
      Integrable loss ν ∧ L ≤ ∫ ω, loss ω ∂ν) :
    L ≤ cappedFixed n k ε := by
  refine le_csInf (planRisks_nonempty (halfCap_zero _ _) _ _) ?_
  rintro _ ⟨seed,d,hd,rfl⟩
  obtain ⟨hi,hL⟩ := h seed d hd
  apply hL.trans
  let r := sSup (planLosses seed d ε)
  have hb : BddAbove (planLosses seed d ε) :=
    bddAbove_Icc.mono (planLosses_range seed d ε)
  have hh : (fun ω => ∫ z, (planOutput d z - μ ω)^2 ∂planLaw _ seed (P ω))
      ≤ᵐ[ν] fun _ => r := by
    filter_upwards [hμ,hP] with ω hw hp
    exact le_csSup hb (show _ ∈ planLosses seed d ε from ⟨μ ω,hw,P ω,hp,rfl⟩)
  simpa [r] using integral_mono_ae hi (integrable_const r) hh

end
end V8.RealModel
