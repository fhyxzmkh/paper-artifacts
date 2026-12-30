import Paper.GaussianGainDiscreteBody
import Paper.SignNormalLimit
import Paper.WeakProbabilityDomination
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

open Filter MeasureTheory Topology
open scoped ENNReal

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

noncomputable def averagedSignProbability (Q : Channel T) : ProbabilityMeasure ℝ :=
  finiteWeightedProbability (averagedMask Q).weight normalizedSignSum
    (averagedMask Q).nonneg (averagedMask Q).mass

theorem averagedSignProbability_bounds_of_density (Q : Channel T) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ u, a ≤ (averagedMask Q).density u ∧
      (averagedMask Q).density u ≤ b) :
    ENNReal.ofReal a • (normalizedSignProbability T : Measure ℝ) ≤ (averagedSignProbability Q : Measure ℝ) ∧
      (averagedSignProbability Q : Measure ℝ) ≤ ENNReal.ofReal b • (normalizedSignProbability T : Measure ℝ) := by
  classical
  let q := averagedMask Q
  let C := (Fintype.card (Row T) : ℝ)
  have hC : 0 < C := by unfold C; rw [cube_card]; positivity
  have hl (u : Row T) : a * C⁻¹ ≤ q.weight u := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hC).2 (by simpa [q, C, MaskLaw.density, mul_comm] using (h u).1)
  have hu (u : Row T) : q.weight u ≤ b * C⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hC).2 (by simpa [q, C, MaskLaw.density, mul_comm] using (h u).2)
  constructor
  · rw [Measure.le_iff]
    intro S hs
    rw [smul_apply, smul_eq_mul, normalizedSignProbability_apply T hs,
      averagedSignProbability, finiteWeightedProbability_apply _ _ _ _ hs, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u _
    by_cases huS : normalizedSignSum u ∈ S
    · simp only [huS, ite_true]
      rw [← ENNReal.ofReal_mul ha]
      exact ENNReal.ofReal_le_ofReal (hl u)
    · simp [huS]
  · rw [Measure.le_iff]
    intro S hs
    rw [smul_apply, smul_eq_mul, normalizedSignProbability_apply T hs,
      averagedSignProbability, finiteWeightedProbability_apply _ _ _ _ hs, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u _
    by_cases huS : normalizedSignSum u ∈ S
    · simp only [huS, ite_true]
      rw [← ENNReal.ofReal_mul hb]
      exact ENNReal.ofReal_le_ofReal (hu u)
    · simp [huS]

theorem averagedSignProbability_density_sandwich (Q : Channel T) {ε : ℝ} (hp : PureLDP Q ε) :
    ∃ a ∈ Set.Icc (1 / Real.exp ε) 1,
      ENNReal.ofReal a • (normalizedSignProbability T : Measure ℝ) ≤
        (averagedSignProbability Q : Measure ℝ) ∧
      (averagedSignProbability Q : Measure ℝ) ≤
        ENNReal.ofReal (Real.exp ε * a) • (normalizedSignProbability T : Measure ℝ) := by
  obtain ⟨a,ha,hA⟩ := averagedMask_density_exists_min_limit_bounds Q hp
  have ha₀ : 0 ≤ a := (div_nonneg zero_le_one (Real.exp_nonneg _)).trans ha.1
  exact ⟨a,ha,averagedSignProbability_bounds_of_density Q ha₀
    (mul_nonneg (Real.exp_nonneg _) ha₀) hA⟩

theorem averagedSignProbability_weak_subsequence_density_bounds {ε : ℝ} {T : ℕ → ℕ}
    (hT : Tendsto T atTop atTop) (Q : ∀ n, Channel (T n)) (hQ : ∀ n, PureLDP (Q n) ε) :
    ∃ a ∈ Set.Icc (1 / Real.exp ε) 1, ∃ P : ProbabilityMeasure ℝ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (fun n => averagedSignProbability (Q (φ n))) atTop (𝓝 P) ∧
      ENNReal.ofReal a • (standardNormalProbability : Measure ℝ) ≤ (P : Measure ℝ) ∧
      (P : Measure ℝ) ≤ ENNReal.ofReal (Real.exp ε * a) • (standardNormalProbability : Measure ℝ) := by
  let p := fun n => averagedSignProbability (Q n)
  let r := fun n => normalizedSignProbability (T n)
  let G := standardNormalProbability
  let R := Real.exp ε
  have hLimR : Tendsto r atTop (𝓝 G) := tendsto_normalizedSignProbability.comp hT
  choose a ha hlo hhi using fun (n : ℕ) => averagedSignProbability_density_sandwich (Q n) (hQ n)
  have haPos (n : ℕ) : 0 < a n := (div_pos zero_lt_one (Real.exp_pos ε)).trans_le (ha n).1
  have hDom (n : ℕ) : (p n : Measure ℝ) ≤ ENNReal.ofReal R • (r n : Measure ℝ) := by
    refine (hhi n).trans (Measure.le_iff.2 fun S _ => ?_)
    simp only [smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (show R * a n ≤ R from by simpa only [mul_one] using mul_le_mul_of_nonneg_left (ha n).2 (Real.exp_nonneg _)))
      zero_le
  obtain ⟨P,φ,hφ,hP⟩ := exists_weakProbability_subsequence_of_domination
    (ENNReal.ofReal_pos.2 (Real.exp_pos ε)).ne' ENNReal.ofReal_ne_top hLimR hDom
  obtain ⟨A,hA,ψ,hψ,hCoef⟩ := (isCompact_Icc (a := 1 / R) (b := 1)).tendsto_subseq
    (fun n => ha (φ n))
  let e := φ ∘ ψ
  have he : StrictMono e := hφ.comp hψ
  have hPLim : Tendsto (p ∘ e) atTop (𝓝 P) := hP.comp hψ.tendsto_atTop
  have hRLim : Tendsto (r ∘ e) atTop (𝓝 G) := hLimR.comp he.tendsto_atTop
  have hALim : Tendsto (a ∘ e) atTop (𝓝 A) := hCoef
  have hA₀ : 0 < A := (div_pos zero_lt_one (Real.exp_pos ε)).trans_le hA.1
  refine ⟨A,hA,P,e,he,hPLim,?_,?_⟩
  · refine weakProbabilityLimit_smul_measure_le (B := ENNReal.ofReal A)
      (ENNReal.ofReal_pos.2 hA₀).ne' ENNReal.ofReal_ne_top hPLim hRLim
      ((ENNReal.continuous_ofReal.tendsto A).comp hALim)
      (Eventually.of_forall fun n => (ENNReal.ofReal_pos.2 (haPos (e n))).ne')
      (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top) (Eventually.of_forall fun n => hlo (e n))
  · refine weakProbabilityLimit_measure_le_smul (B := ENNReal.ofReal (R*A))
      ENNReal.ofReal_ne_top hPLim hRLim
      ((ENNReal.continuous_ofReal.tendsto (R*A)).comp (hALim.const_mul R))
      (Eventually.of_forall fun n => hhi (e n))

theorem probabilityDensity_between_of_measure_bounds {P R : ProbabilityMeasure ℝ} {a b : ℝ≥0∞}
    (hLo : a • (R : Measure ℝ) ≤ (P : Measure ℝ)) (hHi : (P : Measure ℝ) ≤ b • (R : Measure ℝ)) :
    ∃ f : ℝ → ℝ≥0∞, Measurable f ∧ (R : Measure ℝ).withDensity f = (P : Measure ℝ) ∧
      ∀ᵐ x ∂(R : Measure ℝ), f x ∈ Set.Icc a b := by
  let ν : Measure ℝ := P
  let γ : Measure ℝ := R
  let f := ν.rnDeriv γ
  have hAc : ν ≪ γ := Measure.absolutelyContinuous_of_le_smul hHi
  have hRep : γ.withDensity f = ν := ν.withDensity_rnDeriv_eq γ hAc
  have hMeas : Measurable f := ν.measurable_rnDeriv γ
  refine ⟨f,hMeas,hRep,?_⟩
  have hL : (fun _ => a) ≤ᵐ[γ] f := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun S hS _ => ?_
    rw [← withDensity_apply f hS, hRep, setLIntegral_const]
    simpa only [smul_apply, smul_eq_mul] using hLo S
  have hH : f ≤ᵐ[γ] (fun _ => b) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hMeas fun S hS _ => ?_
    rw [← withDensity_apply f hS, hRep, setLIntegral_const]
    simpa only [smul_apply, smul_eq_mul] using hHi S
  exact hL.and hH

end Paper
