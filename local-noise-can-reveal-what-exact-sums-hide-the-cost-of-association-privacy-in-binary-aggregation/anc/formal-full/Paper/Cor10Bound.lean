import Paper.Cor10
import Paper.ScoreIdentity
import Paper.Testing

open scoped BigOperators
open MeasureTheory

set_option autoImplicit false

namespace Paper

open ScalarRisk Score

variable {n : ℕ}

private theorem countOutputOfRandomSigns (θ μ : ℝ) (k : Fin (n + 1)) :
    (∑ x : Bits n, signSampleMass n θ x * countMass μ x k) = observedMass n μ θ k := by
  calc
    _ = ∑ x : Bits n, bitWeight θ (fun _ => true) x *
        countMass μ (representative (bitCount x)) k := by
      apply Finset.sum_congr rfl
      intro x _
      rw [countMass_of_count_eq μ (bitCount_representative (bitCount x))]
      rfl
    _ = ∑ j, countMass θ (fun _ : Fin n => true) j * countMass μ (representative j) k :=
      (sum_countMass_mul θ (fun _ => true) (fun j => countMass μ (representative j) k)).symm
    _ = _ := by
      rw [countMass_comp, observedMass_eq_countMass, mul_comm θ μ]

private theorem worstScalarError_nonneg {μ : ℝ} (hμ : μ ∈ Set.Icc 0 1)
    (d : Fin (n + 1) → ℝ) : 0 ≤ worstError (scalarMass n μ) (scalarTarget n) d :=
  worstError_nonneg _ _ d (fun r k => countMass_nonneg hμ (representative r) k)

private theorem populationError_le (hn : 0 < n) {μ θ : ℝ} (hμ : μ ∈ Set.Icc 0 1)
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (d : Fin (n + 1) → ℝ) :
    (∑ k, observedMass n μ θ k * (2 * d k - 1 - θ) ^ 2) ≤
      (2 * Real.sqrt (worstError (scalarMass n μ) (scalarTarget n) d) +
        1 / Real.sqrt (n : ℝ)) ^ 2 := by
  classical
  let W := worstError (scalarMass n μ) (scalarTarget n) d
  let g (k : Fin (n + 1)) := 2 * d k - 1
  let mass (p : Bits n × Fin (n + 1)) := signSampleMass n θ p.1 * countMass μ p.1 p.2
  have hNon (p : Bits n × Fin (n + 1)) : 0 ≤ mass p :=
    mul_nonneg (signSampleMass_nonneg n hθ _) (countMass_nonneg hμ _ _)
  have hRaw (x : Bits n) : (∑ k, mass (x, k)) = signSampleMass n θ x := by
    simp only [mass, ← Finset.mul_sum, countMass_sum, mul_one]
  have hOut (k : Fin (n + 1)) : (∑ x : Bits n, mass (x, k)) = observedMass n μ θ k :=
    countOutputOfRandomSigns θ μ k
  have hEmp :
      (∑ z, mass z * (g z.2 - empiricalSignMean z.1) ^ 2) ≤ 4 * W := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ x, signSampleMass n θ x * (4 * W) := by
        apply Finset.sum_le_sum
        intro x _
        have hOne : (∑ k, mass (x, k) * (g k - empiricalSignMean x)^2) =
            signSampleMass n θ x *
              (4 * squaredError (scalarMass n μ) (scalarTarget n) d (bitCount x)) := by
          unfold squaredError scalarMass
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [countMass_of_count_eq μ (bitCount_representative (bitCount x))]
          unfold mass g empiricalSignMean scalarTarget
          ring
        rw [hOne]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (squaredError_le_worstError _ _ d (bitCount x)) (by norm_num))
          (signSampleMass_nonneg n hθ x)
      _ = _ := by rw [← Finset.sum_mul, signSampleMass_sum, one_mul]
  have hRMS : finiteRMS mass (fun z => g z.2 - empiricalSignMean z.1) ≤ 2 * Real.sqrt W := by
    unfold finiteRMS
    calc
      _ ≤ Real.sqrt (4 * W) := Real.sqrt_le_sqrt hEmp
      _ = _ := by rw [Real.sqrt_mul (by norm_num)]; norm_num
  have hShift := abs_le.mp (empiricalSignMean_transfer hn θ mass g hNon hRaw)
  have hPopRMS : finiteRMS mass (fun z => g z.2 - θ) ≤ 2 * Real.sqrt W + 1 / Real.sqrt (n : ℝ) :=
    by linarith [hShift.1]
  have hPop : (∑ z, mass z * (g z.2 - θ)^2) =
      ∑ k, observedMass n μ θ k * (g k - θ)^2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [← Finset.sum_mul, hOut]
  change Real.sqrt (∑ z, mass z * (g z.2 - θ)^2) ≤ _ at hPopRMS
  rw [hPop] at hPopRMS
  have h0 : 0 ≤ ∑ k, observedMass n μ θ k * (g k - θ)^2 := by
    rw [← hPop]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hNon z) (sq_nonneg _)
  change ∑ k, observedMass n μ θ k * (g k - θ)^2 ≤ _
  calc
    _ = (Real.sqrt (∑ k, observedMass n μ θ k * (g k - θ)^2))^2 := (Real.sq_sqrt h0).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hPopRMS 2

/-- The explicit score lower bound for empirical proportions. -/
noncomputable def approxScoreBound (n : ℕ) (u : ℝ) : ℝ :=
  (1 / 4) * (max 0
    (Real.sqrt (((n : ℝ) * u^2 / (1 - u^2) + Real.pi^2)⁻¹) - 1 / Real.sqrt (n : ℝ)))^2

theorem scalarRisk_ge_approxScoreBound (hn : 0 < n) {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    approxScoreBound n u ≤ Rn n u := by
  unfold Rn minimax
  apply le_ciInf
  intro d
  let W := worstError (scalarMass n u) (scalarTarget n) d
  let g (k : Fin (n + 1)) := 2 * d k - 1
  let B := ((n : ℝ) * u^2 / (1 - u^2) + Real.pi^2)⁻¹
  let Z := 2 * Real.sqrt W + 1 / Real.sqrt (n : ℝ)
  have hLower : B ≤ localizedBayesRisk n 1 u g := by
    simpa [B] using localizedBayesRisk_lower n (a := 1) (by norm_num) hu (by simpa) g
  have hA : IntervalIntegrable (fun θ => priorAmplitude 1 θ ^ 2) volume (-1) 1 :=
    ((continuous_priorAmplitude 1).pow 2).intervalIntegrable _ _
  have hPopC : Continuous (fun θ => ∑ k, observedMass n u θ k * (g k - θ)^2) := by
    apply continuous_finsetSum Finset.univ
    intro k _
    unfold observedMass binomialCountMass
    fun_prop
  have hpI : IntervalIntegrable (fun θ => priorAmplitude 1 θ ^ 2 *
      (∑ k, observedMass n u θ k * (g k - θ)^2)) volume (-1) 1 :=
    (((continuous_priorAmplitude 1).pow 2).mul hPopC).intervalIntegrable _ _
  have hUpper : localizedBayesRisk n 1 u g ≤ Z^2 := by
    rw [localizedBayesRisk_eq_weighted]
    calc
      _ ≤ ∫ θ in (-1 : ℝ)..1, priorAmplitude 1 θ ^ 2 * Z^2 := by
        refine intervalIntegral.integral_mono_on (by norm_num) hpI (hA.mul_const _) ?_
        intro θ hθ
        exact mul_le_mul_of_nonneg_left (populationError_le hn ⟨hu, hu'.le⟩ hθ d) (sq_nonneg _)
      _ = _ := by
        rw [intervalIntegral.integral_mul_const, integral_priorAmplitude_sq (by norm_num : (0 : ℝ) < 1),
          one_mul]
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hroot := Real.sqrt_le_sqrt (hLower.trans hUpper)
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hZ] at hroot
  have hW : 0 ≤ W := worstScalarError_nonneg ⟨hu, hu'.le⟩ d
  have hm : max 0 (Real.sqrt B - 1 / Real.sqrt (n : ℝ)) ≤ 2 * Real.sqrt W := by
    apply max_le (by positivity)
    dsimp only [Z] at hroot
    linarith
  have hsq := pow_le_pow_left₀ (le_max_left 0 _) hm 2
  rw [mul_pow, Real.sq_sqrt hW] at hsq
  change (1 / 4) * (max 0 (Real.sqrt B - 1 / Real.sqrt (n : ℝ)))^2 ≤ W
  linarith

/-- Quantitative lower bound in Corollary 10 at every upper bound on the
maximum feasible equal gain. -/
theorem corollary10_score_lower {T : ℕ} {ε δ u : ℝ} (hT : 0 < T) (hn : 2 ≤ n)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hδ' : δ < 1) (hu : approxOptimalGain T ε δ ≤ u) (hu' : u < 1) :
    approxScoreBound n u ≤ Rn n (approxOptimalGain T ε δ) := by
  have hGain := approxOptimalGain_bounds hT hε hδ hδ'
  exact (scalarRisk_ge_approxScoreBound (by omega) (hGain.1.le.trans hu) hu').trans
    (Rn_monotone hGain.1.le hu hu'.le)

end Paper
