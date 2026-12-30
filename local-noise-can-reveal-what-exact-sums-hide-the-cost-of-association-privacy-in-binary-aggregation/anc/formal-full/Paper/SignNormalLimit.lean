import Paper.CubeTail
import Paper.TriangularLaw
import Mathlib.Probability.Distributions.Gaussian.Real

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

set_option autoImplicit false

namespace Paper

private theorem fairSignWeight_mass : (∑ _ : Bool, (1 / 2 : ℝ)) = 1 := by
  norm_num [Fintype.sum_bool]

noncomputable def normalizedSignProbability (T : ℕ) : ProbabilityMeasure ℝ :=
  finiteProductProbability T (fun _ : Bool => (1 / 2 : ℝ)) sign (fun _ => by norm_num)
    fairSignWeight_mass

noncomputable def standardNormalProbability : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 1, inferInstance⟩

open scoped Classical in
theorem normalizedSignProbability_apply (T : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    (normalizedSignProbability T : Measure ℝ) s =
      ∑ y : Row T, if normalizedSignSum y ∈ s then ENNReal.ofReal (Fintype.card (Row T) : ℝ)⁻¹ else 0 := by
  rw [normalizedSignProbability, finiteProductProbability_apply _ _ _ _ _ hs]
  have h (y : Row T) : (Real.sqrt (T : ℝ))⁻¹ • (∑ i, sign (y i)) = normalizedSignSum y := by
    simp [normalizedSignSum, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hP : (∏ _i : Fin T, (1 / 2 : ℝ)) = (Fintype.card (Row T) : ℝ)⁻¹ := by
    simp [Finset.prod_const]
  simp only [h, hP]

theorem tendsto_normalizedSignProbability :
    Tendsto normalizedSignProbability atTop (𝓝 standardNormalProbability) := by
  refine tendsto_finiteProductProbability_of_variance (m := id) tendsto_id
    (α := fun _ => Bool) (fun _ _ => (1 / 2 : ℝ)) (fun _ => sign)
    (fun _ _ => by norm_num) (fun _ => fairSignWeight_mass)
    (fun _ => Equiv.swap true false) (fun _ _ => rfl) ?_
    standardNormalProbability (fun t => t^2) ?_ ?_ ?_
  · intro _ b
    cases b <;> norm_num [Equiv.swap_apply_def, sign]
  · intro t
    change charFun (gaussianReal 0 1) t = _
    rw [charFun_gaussianReal]
    push_cast
    simp
    congr 1
    ring
  · intro t
    have h : (∑ b : Bool, (1 / 2 : ℝ) * inner ℝ (sign b) t ^ 2) = t ^ 2 := by
      simp [sign]
    simpa only [h] using tendsto_const_nhds (x := t^2)
  · intro t
    refine ⟨t ^ 4, fun j => le_of_eq ?_⟩
    simp [sign]
    ring

theorem uniformMean_boundedWeight_normalizedSignSum_tail_pow {T : ℕ} (hT : 0 < T)
    {R B : ℝ} (hR : 0 ≤ R) (hB : 0 < B) (j : ℕ) (w : Row T → ℝ)
    (hw : ∀ y, 0 ≤ w y ∧ w y ≤ R) :
    uniformMean (fun y => if B ≤ |normalizedSignSum y| then w y * |normalizedSignSum y| ^ j else 0) ≤
      R * (((j + 1).factorial : ℝ) * (2 * Real.exp (1 / 2))) / B := by
  have hf (y : Row T) :
      (if B ≤ |normalizedSignSum y| then w y * |normalizedSignSum y| ^ j else 0) ≤
        (R / B) * |normalizedSignSum y| ^ (j + 1) := by
    let u := |normalizedSignSum y|
    have hu : 0 ≤ u := abs_nonneg _
    change (if B ≤ u then w y * u^j else 0) ≤ (R / B) * u^(j+1)
    split_ifs with h
    · calc
        w y * u ^ j ≤ R * u ^ j := mul_le_mul_of_nonneg_right (hw y).2 (pow_nonneg hu _)
        _ ≤ (R / B) * u ^ (j+1) := by
          rw [div_mul_eq_mul_div]
          apply (le_div_iff₀ hB).2
          simpa only [pow_succ, mul_assoc] using
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (pow_nonneg hu j)) hR
    · positivity
  have hSum := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ) fun y _ => hf y)
    (Nat.cast_nonneg (Fintype.card (Row T)))
  have hMoment := uniform_normalizedSignSum_abs_moment hT (j + 1)
  unfold uniformMean at *
  rw [← Finset.mul_sum, mul_div_assoc] at hSum
  exact hSum.trans ((mul_le_mul_of_nonneg_left hMoment (div_nonneg hR hB.le)).trans_eq (by ring))

theorem uniformIntegrable_boundedWeight_normalizedSignSum_powers {R : ℝ} (hR : 0 ≤ R) (j : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ⦃T : ℕ⦄, 0 < T → ∀ (w : Row T → ℝ), (∀ y, 0 ≤ w y ∧ w y ≤ R) →
      uniformMean (fun y => if B ≤ |normalizedSignSum y| then w y * |normalizedSignSum y| ^ j else 0) ≤ δ := by
  let C : ℝ := R * (((j + 1).factorial : ℝ) * (2 * Real.exp (1 / 2)))
  let B := C / δ + 1
  have hC : 0 ≤ C := by unfold C; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B, hB, fun T hT w hw => (uniformMean_boundedWeight_normalizedSignSum_tail_pow hT hR hB j w hw).trans ?_⟩
  change C / B ≤ δ
  apply (div_le_iff₀ hB).2
  unfold B
  rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one]
  linarith

theorem normalizedSignProbability_eq_sum_dirac (T : ℕ) :
    (normalizedSignProbability T : Measure ℝ) =
      ∑ y : Row T, ENNReal.ofReal (Fintype.card (Row T) : ℝ)⁻¹ • Measure.dirac (normalizedSignSum y) := by
  classical
  ext s hs
  rw [normalizedSignProbability_apply T hs, FunLike.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro y _
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  by_cases h : normalizedSignSum y ∈ s <;> simp [h, Set.indicator]

theorem normalizedSignProbability_integral (T : ℕ) (f : ℝ → ℝ) :
    (∫ x, f x ∂(normalizedSignProbability T : Measure ℝ)) =
      uniformMean (fun y : Row T => f (normalizedSignSum y)) := by
  rw [normalizedSignProbability_eq_sum_dirac, integral_finsetSum_measure]
  · have hCard : 0 ≤ (Fintype.card (Row T) : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hCard, smul_eq_mul,
      ← Finset.mul_sum, uniformMean, div_eq_inv_mul]
  · intro y _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem normalizedSignProbability_abs_moment {T : ℕ} (hT : 0 < T) (j : ℕ) :
    (∫ x, |x|^j ∂(normalizedSignProbability T : Measure ℝ)) ≤
      (j.factorial : ℝ) * (2 * Real.exp (1/2)) := by
  rw [normalizedSignProbability_integral]
  exact uniform_normalizedSignSum_abs_moment hT j

theorem normalizedSignProbability_abs_moment_tail {T : ℕ} (hT : 0 < T) (j : ℕ)
    {B : ℝ} (hB : 0 < B) :
    (∫ x, if B ≤ |x| then |x|^j else 0 ∂(normalizedSignProbability T : Measure ℝ)) ≤
      ((j+1).factorial : ℝ) * (2 * Real.exp (1/2)) / B := by
  rw [normalizedSignProbability_integral]
  simpa only [one_mul] using uniformMean_boundedWeight_normalizedSignSum_tail_pow hT
    (show 0 ≤ (1 : ℝ) by norm_num) hB j (fun _ => 1) (fun _ => by norm_num)

end Paper
