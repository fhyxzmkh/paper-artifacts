import Paper.DiscreteHermiteBody
import Paper.SignNormalLimit

set_option autoImplicit false

namespace Paper

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable def layerSignPoint (T : ℕ) (k : Fin (T+1)) : ℝ :=
  ((T : ℝ)-2*(k.val : ℝ))/Real.sqrt T

theorem normalizedSignSum_eq_layerSignPoint {T : ℕ} (u : Row T) :
    normalizedSignSum u = layerSignPoint T (layerIndex u) := by
  have h (i : Fin T) : sign (u i) = (1 : ℝ)-2*(if u i = false then 1 else 0) := by
    cases u i <;> norm_num [sign]
  have hc : (∑ i : Fin T, (if u i = false then (1 : ℝ) else 0)) =
      ((layerIndex u).val : ℝ) := by
    simp [layerIndex,negativeCoordinates,Finset.sum_boole]
  unfold normalizedSignSum layerSignPoint
  rw [show (∑ i, sign (u i)) = (T : ℝ)-2*((layerIndex u).val : ℝ) by
    simp only [h,Finset.sum_sub_distrib,← Finset.mul_sum,hc,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one]]

theorem layerReference_map_layerSignPoint (T : ℕ) :
    (layerReference T).map (layerSignPoint T) = (normalizedSignProbability T : Measure ℝ) := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_of_finite _) hs, normalizedSignProbability_apply T hs]
  rw [layerReference, PMF.toMeasure_apply _ (hs.preimage (measurable_of_finite _)), tsum_fintype]
  simp only [Set.indicator, Set.mem_preimage,layerReferencePMF,PMF.ofFinset_apply]
  let f (k : Fin (T+1)) := if layerSignPoint T k ∈ s then ((2 : ℝ)^T)⁻¹ else 0
  have hf (k : Fin (T+1)) : 0 ≤ f k := by unfold f; split <;> positivity
  calc
    _ = ENNReal.ofReal (∑ k : Fin (T+1), (T.choose k.val : ℝ)*f k) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hf k))]
      apply Finset.sum_congr rfl
      intro k _
      unfold f layerReferenceMass
      split_ifs <;> simp [div_eq_mul_inv]
    _ = ENNReal.ofReal (∑ y : Row T, f (layerIndex y)) := by rw [sum_by_layers]
    _ = _ := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => hf (layerIndex y))]
      apply Finset.sum_congr rfl
      intro y _
      rw [normalizedSignSum_eq_layerSignPoint]
      unfold f
      split_ifs <;> simp

theorem integrable_normalizedSignProbability (T : ℕ) (g : ℝ → ℝ) (hg : Measurable g) :
    Integrable g (normalizedSignProbability T : Measure ℝ) := by
  rw [← layerReference_map_layerSignPoint]
  apply (integrable_map_measure hg.aestronglyMeasurable (measurable_of_finite _).aemeasurable).mpr
  exact (layerReference_memLp T 1 (g ∘ layerSignPoint T)).integrable le_rfl

theorem integral_normalizedSignProbability_eq_uniformMean (T : ℕ) (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ x, g x ∂(normalizedSignProbability T : Measure ℝ)) =
      uniformMean (fun y : Row T => g (normalizedSignSum y)) := by
  rw [← layerReference_map_layerSignPoint,
    integral_map (measurable_of_finite _).aemeasurable hg.aestronglyMeasurable,integral_layerReference]
  simp only [uniformMean,normalizedSignSum_eq_layerSignPoint,cube_card,
    Nat.cast_pow,Nat.cast_ofNat,layerReferenceMass]
  rw [sum_by_layers (fun k => g (layerSignPoint T k)),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [div_mul_eq_mul_div]

theorem integral_normalizedSignProbability_abs_pow_le (T j : ℕ) :
    (∫ x : ℝ, |x|^j ∂(normalizedSignProbability T : Measure ℝ)) ≤
      (j.factorial : ℝ)*(2*Real.exp (1/2)) := by
  rw [integral_normalizedSignProbability_eq_uniformMean T _ (by fun_prop)]
  by_cases hT : 0 < T
  · exact uniform_normalizedSignSum_abs_moment hT j
  · have he : T = 0 := by omega
    subst T
    have he' : ∀ y : Row 0, normalizedSignSum y = 0 := by simp [normalizedSignSum]
    simp only [he',abs_zero,uniformMean,Finset.sum_const,Finset.card_univ,cube_card,pow_zero,
      Nat.cast_one,nsmul_eq_mul,one_mul,div_one]
    have hf : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
    have hE : 1 ≤ 2*Real.exp (1/2) := by
      linarith [Real.one_le_exp_iff.2 (by norm_num : (0 : ℝ) ≤ 1/2)]
    exact (zero_pow_le_one j).trans (one_le_mul_of_one_le_of_one_le hf hE)

end Paper

