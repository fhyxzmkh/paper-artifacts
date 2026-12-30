import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Regular

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

set_option autoImplicit false

namespace Paper

theorem weakProbabilityLimit_measure_le_smul
    {ι : Type*} {L : Filter ι} [NeBot L]
    {p q : ι → ProbabilityMeasure ℝ} {P Q : ProbabilityMeasure ℝ}
    {b : ι → ℝ≥0∞} {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hp : Tendsto p L (𝓝 P)) (hq : Tendsto q L (𝓝 Q))
    (hb : Tendsto b L (𝓝 B))
    (hdom : ∀ᶠ i in L, (p i : Measure ℝ) ≤ b i • (q i : Measure ℝ)) :
    (P : Measure ℝ) ≤ B • (Q : Measure ℝ) := by
  have hTest (f : BoundedContinuousFunction ℝ ℝ≥0) (hf : ∀ x, f x ≤ 1) :
      (∫⁻ x, f x ∂(P : Measure ℝ)) ≤ B * ∫⁻ x, f x ∂(Q : Measure ℝ) := by
    have hP := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hp f
    have hQ := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hq f
    have hfin : (∫⁻ x, f x ∂(Q : Measure ℝ)) ≠ ⊤ := by
      have hle : (∫⁻ x, f x ∂(Q : Measure ℝ)) ≤ 1 := by
        calc
          _ ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂(Q : Measure ℝ) :=
            lintegral_mono fun x => ENNReal.coe_le_coe.2 (hf x)
          _ = _ := by simp
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
    refine le_of_tendsto_of_tendsto hP (ENNReal.Tendsto.mul hb (Or.inr hfin) hQ (Or.inr hB)) ?_
    filter_upwards [hdom] with i hi
    calc
      _ ≤ ∫⁻ x, f x ∂(b i • (q i : Measure ℝ)) := lintegral_mono' hi le_rfl
      _ = _ := by rw [lintegral_smul_measure, smul_eq_mul]
  have hClosed (F : Set ℝ) (hF : IsClosed F) : (P : Measure ℝ) F ≤ B * (Q : Measure ℝ) F := by
    let δ (n : ℕ) : ℝ := 1 / (n + 1)
    have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
    have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hP := tendsto_lintegral_thickenedIndicator_of_isClosed (P : Measure ℝ) hF hδ hδlim
    have hQ := tendsto_lintegral_thickenedIndicator_of_isClosed (Q : Measure ℝ) hF hδ hδlim
    refine le_of_tendsto_of_tendsto' hP (ENNReal.Tendsto.const_mul hQ (Or.inr hB)) fun n => ?_
    exact hTest (thickenedIndicator (hδ n) F) (thickenedIndicator_le_one (hδ n) F)
  rw [Measure.le_iff]
  intro S hS
  rw [hS.measure_eq_iSup_isCompact (P : Measure ℝ), smul_apply, smul_eq_mul]
  refine iSup_le fun K => iSup_le fun hKS => iSup_le fun hK => ?_
  exact (hClosed K hK.isClosed).trans (mul_le_mul_of_nonneg_left (measure_mono hKS) zero_le)

theorem exists_weakProbability_subsequence_of_domination
    {p q : ℕ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    {B : ℝ≥0∞} (hB₀ : B ≠ 0) (hB : B ≠ ⊤)
    (hq : Tendsto q atTop (𝓝 Q))
    (hdom : ∀ i, (p i : Measure ℝ) ≤ B • (q i : Measure ℝ)) :
    ∃ P : ProbabilityMeasure ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (p ∘ φ) atTop (𝓝 P) := by
  have hRef : IsTightMeasureSet {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ insert Q (range q)} :=
    isTightMeasureSet_of_isCompact_closure hq.isCompact_insert_range.closure
  have hCand : IsTightMeasureSet {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ range p} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hRef ⊢
    intro ε hε
    obtain ⟨K,hK,hRef'⟩ := hRef (ε/B) (ENNReal.div_pos hε.ne' hB)
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨μ,⟨i,rfl⟩,rfl⟩
    have hQ := hRef' (q i : Measure ℝ) ⟨q i, mem_insert_of_mem _ (mem_range_self i), rfl⟩
    calc
      (p i : Measure ℝ) Kᶜ ≤ (B • (q i : Measure ℝ)) Kᶜ := hdom i Kᶜ
      _ = B * (q i : Measure ℝ) Kᶜ := by rw [smul_apply, smul_eq_mul]
      _ ≤ B * (ε/B) := mul_le_mul_of_nonneg_left hQ zero_le
      _ = ε := ENNReal.mul_div_cancel hB₀ hB
  obtain ⟨P,_,φ,hφ,hP⟩ := (isCompact_closure_of_isTightMeasureSet hCand).tendsto_subseq
    (fun i => subset_closure (mem_range_self i))
  exact ⟨P,φ,hφ,hP⟩

private theorem smul_measure_le_iff_le_inv_smul {P Q : Measure ℝ} {B : ℝ≥0∞}
    (hB₀ : B ≠ 0) (hB : B ≠ ⊤) : B • Q ≤ P ↔ Q ≤ B⁻¹ • P := by
  rw [Measure.le_iff, Measure.le_iff]
  simp only [smul_apply, smul_eq_mul]
  constructor <;> intro h S hS
  · calc
      _ = B⁻¹ * (B * Q S) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hB₀ hB, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (h S hS) zero_le
  · calc
      _ ≤ B * (B⁻¹ * P S) := mul_le_mul_of_nonneg_left (h S hS) zero_le
      _ = _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel hB₀ hB, one_mul]

theorem weakProbabilityLimit_smul_measure_le
    {ι : Type*} {L : Filter ι} [NeBot L]
    {p q : ι → ProbabilityMeasure ℝ} {P Q : ProbabilityMeasure ℝ}
    {b : ι → ℝ≥0∞} {B : ℝ≥0∞} (hB₀ : B ≠ 0) (hB : B ≠ ⊤)
    (hp : Tendsto p L (𝓝 P)) (hq : Tendsto q L (𝓝 Q)) (hb : Tendsto b L (𝓝 B))
    (hb₀ : ∀ᶠ i in L, b i ≠ 0) (hbTop : ∀ᶠ i in L, b i ≠ ⊤)
    (hdom : ∀ᶠ i in L, b i • (q i : Measure ℝ) ≤ (p i : Measure ℝ)) :
    B • (Q : Measure ℝ) ≤ (P : Measure ℝ) := by
  apply (smul_measure_le_iff_le_inv_smul hB₀ hB).2
  refine weakProbabilityLimit_measure_le_smul (B := B⁻¹)
    (by simpa using hB₀) hq hp (tendsto_inv_iff.2 hb) ?_
  filter_upwards [hdom,hb₀,hbTop] with i hi hi₀ hiT
  exact (smul_measure_le_iff_le_inv_smul hi₀ hiT).1 hi

end Paper
