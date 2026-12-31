import V8Math.Band
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

namespace WorstOpening

abbrev G : Measure ℝ := gaussianReal 0 1

abbrev bandLower : Measure ℝ := (1 / 2 : NNReal) • G

abbrev bandUpper : Measure ℝ := (3 / 2 : NNReal) • G

def laws : Set (ProbabilityMeasure ℝ) :=
  {P | bandLower ≤ (P : Measure ℝ) ∧ (P : Measure ℝ) ≤ bandUpper}

theorem mem_laws {P : ProbabilityMeasure ℝ} :
    P ∈ laws ↔ InBand 0 (1 / 2) (P : Measure ℝ) := by
  constructor
  · intro h
    let p : Measure ℝ := P
    have hu : p ≤ (3 / 2 : ℝ≥0∞) • G := by
      apply Measure.le_iff'.mpr
      intro s
      have hh := Measure.le_iff'.1 h.2 s
      simpa [p, bandUpper, smul_apply] using hh
    have ha : p ≪ G := Measure.absolutelyContinuous_of_le_smul hu
    have hwd : G.withDensity (p.rnDeriv G) = p := Measure.withDensity_rnDeriv_eq _ _ ha
    have hm := Measure.measurable_rnDeriv p G
    have hlo : (fun _ : ℝ ↦ (1 / 2 : ℝ≥0∞)) ≤ᵐ[G] p.rnDeriv G := by
      apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const
      intro s hs _
      rw [lintegral_const, Measure.restrict_apply_univ, ← withDensity_apply _ hs, hwd]
      simpa [bandLower, Measure.coe_nnreal_smul_apply] using Measure.le_iff'.1 h.1 s
    have hup : p.rnDeriv G ≤ᵐ[G] (fun _ : ℝ ↦ (3 / 2 : ℝ≥0∞)) := by
      apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm
      intro s hs _
      rw [lintegral_const, Measure.restrict_apply_univ, ← withDensity_apply _ hs, hwd]
      simpa only [smul_apply, smul_eq_mul] using Measure.le_iff'.1 hu s
    refine ⟨inferInstance, fun x ↦ (p.rnDeriv G x).toReal, hm.ennreal_toReal, ?_, ?_⟩
    · filter_upwards [hlo, hup, Measure.rnDeriv_lt_top p G] with x h₁ h₂ ht
      constructor
      · convert ENNReal.toReal_mono ht.ne h₁ using 1; norm_num
      · convert ENNReal.toReal_mono (by norm_num : (3 / 2 : ℝ≥0∞) ≠ ⊤) h₂ using 1; norm_num
    · calc
        p = G.withDensity (p.rnDeriv G) := hwd.symm
        _ = _ := by
          apply withDensity_congr_ae
          filter_upwards [Measure.rnDeriv_lt_top p G] with x hx
          exact (ENNReal.ofReal_toReal hx.ne).symm
  · intro h
    constructor
    · apply Measure.le_iff.mpr
      intro s hs
      apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
      have hh := (band_event (le_refl (1 / 2 : ℝ)) h hs).1
      change bandLower.real s ≤ (P : Measure ℝ).real s
      norm_num [bandLower] at hh ⊢
      exact hh
    · apply Measure.le_iff.mpr
      intro s hs
      apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
      have hh := (band_event (le_refl (1 / 2 : ℝ)) h hs).2
      change (P : Measure ℝ).real s ≤ bandUpper.real s
      norm_num [bandUpper] at hh ⊢
      exact hh

theorem laws_isClosed : IsClosed laws := by
  apply isClosed_of_closure_subset
  intro P hP
  let L := 𝓝[laws] P
  have : L.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hP
  have ht : Tendsto (id : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ) L (𝓝 P) :=
    nhdsWithin_le_nhds
  have hmem : ∀ᶠ X in L, X ∈ laws := self_mem_nhdsWithin
  have hclosed (s : Set ℝ) (hs : IsClosed s) : bandLower s ≤ (P : Measure ℝ) s := by
    calc
      _ = L.limsup (fun _ : ProbabilityMeasure ℝ ↦ bandLower s) := (limsup_const _).symm
      _ ≤ L.limsup (fun X : ProbabilityMeasure ℝ ↦ (X : Measure ℝ) s) :=
        limsup_le_limsup (hmem.mono fun _ hX ↦ Measure.le_iff'.1 hX.1 s)
      _ ≤ _ := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hs
  have hopen (s : Set ℝ) (hs : IsOpen s) : (P : Measure ℝ) s ≤ bandUpper s := by
    calc
      _ ≤ L.liminf (fun X : ProbabilityMeasure ℝ ↦ (X : Measure ℝ) s) :=
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hs
      _ ≤ L.liminf (fun _ : ProbabilityMeasure ℝ ↦ bandUpper s) :=
        liminf_le_liminf (hmem.mono fun _ hX ↦ Measure.le_iff'.1 hX.2 s)
      _ = _ := liminf_const _
  constructor
  · apply Measure.le_iff.mpr
    intro s hs
    rw [hs.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top bandLower s)]
    exact iSup_le fun K ↦ iSup_le fun hKs ↦ iSup_le fun hK ↦
      (hclosed K hK).trans (measure_mono hKs)
  · apply Measure.le_iff'.mpr
    intro s
    rw [s.measure_eq_iInf_isOpen bandUpper]
    exact le_iInf fun U ↦ le_iInf fun hsU ↦ le_iInf fun hU ↦
      (measure_mono hsU).trans (hopen U hU)

theorem laws_isCompact : IsCompact laws := by
  rw [← laws_isClosed.closure_eq]
  apply isCompact_closure_of_isTightMeasureSet
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  have ht : IsTightMeasureSet ({bandUpper} : Set (Measure ℝ)) := isTightMeasureSet_singleton
  obtain ⟨K, hK, hUK⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ε hε
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  exact (Measure.le_iff'.1 hP.2 _).trans (hUK _ (by simp))

def closedEvent (c : ℝ) : Set (ℝ × ℝ) := (fun xy ↦ |xy.1 - xy.2|) ⁻¹' Iic c

theorem closedEvent_closed (c : ℝ) : IsClosed (closedEvent c) :=
  isClosed_Iic.preimage (by fun_prop)

def closedCost (c : ℝ) (P : ProbabilityMeasure ℝ) : ℝ :=
  ((P : Measure ℝ).prod (P : Measure ℝ)).real (closedEvent c)

private theorem law_singleton_null {P : ProbabilityMeasure ℝ} (hP : P ∈ laws) (x : ℝ) :
    (P : Measure ℝ) {x} = 0 := by
  have hs : (P : Measure ℝ) ≤ (3 / 2 : ℝ≥0∞) • G := by
    apply Measure.le_iff'.mpr
    intro s
    simpa [bandUpper, smul_apply] using Measure.le_iff'.1 hP.2 s
  have ha : (P : Measure ℝ) ≪ G := Measure.absolutelyContinuous_of_le_smul hs
  exact (ha.trans (gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero)) (by simp)

private theorem closedEvent_frontier_null (c : ℝ) {P : ProbabilityMeasure ℝ} (hP : P ∈ laws) :
    ((P : Measure ℝ).prod (P : Measure ℝ)) (frontier (closedEvent c)) = 0 := by
  let f : ℝ × ℝ → ℝ := fun xy ↦ |xy.1 - xy.2|
  have hf : Continuous f := by fun_prop
  have hs : frontier (closedEvent c) ⊆ f ⁻¹' {c} := by
    exact (hf.frontier_preimage_subset (Iic c)).trans (preimage_mono (frontier_Iic_subset c))
  suffices hh : ((P : Measure ℝ).prod (P : Measure ℝ)) (f ⁻¹' {c}) = 0 by
    exact measure_mono_null hs hh
  rw [Measure.prod_apply ((measurableSet_singleton c).preimage hf.measurable)]
  rw [lintegral_congr (g := fun _ : ℝ ↦ 0)]
  · simp
  · intro x
    apply measure_mono_null (t := {x - c} ∪ {x + c})
    · intro y hy
      change |x - y| = c at hy
      rcases abs_choice (x-y) with h | h
      · exact Or.inl (by simp; linarith)
      · exact Or.inr (by simp; linarith)
    · exact measure_union_null (law_singleton_null hP _) (law_singleton_null hP _)

theorem closedCost_continuousOn (c : ℝ) : ContinuousOn (closedCost c) laws := by
  intro P hP
  have hprod : Continuous (fun X : ProbabilityMeasure ℝ ↦ X.prod X) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (hprod.continuousAt.continuousWithinAt (s := laws) (x := P))
    (closedEvent_frontier_null c hP)
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht

theorem exists_closedCost_minimizer (c : ℝ) :
    ∃ P ∈ laws, IsMinOn (closedCost c) laws P := by
  refine laws_isCompact.exists_isMinOn ?_ (closedCost_continuousOn c)
  exact ⟨⟨G, inferInstance⟩, mem_laws.mpr (gaussian_in_band 0 (by norm_num))⟩

end WorstOpening
end
end V8.RealModel
