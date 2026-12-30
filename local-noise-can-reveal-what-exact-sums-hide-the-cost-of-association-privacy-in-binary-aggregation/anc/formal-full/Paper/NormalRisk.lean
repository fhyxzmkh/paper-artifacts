import Paper.Targets

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Paper

theorem normalMinimax_zero : normalMinimax 0 = 1 := by
  let μ := gaussianReal 0 1
  let P := Set.Icc (-1 : ℝ) 1
  let A := {d : ℝ → ℝ // Measurable d}
  let L (d : A) (θ : P) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal ((d.val z - θ.val) ^ 2) ∂μ
  have hnormal : normalMinimax 0 = (⨅ d : A, ⨆ θ : P, L d θ).toReal := by
    simp [normalMinimax, L, μ, A, P]
  rw [hnormal]
  have he : (⨅ d : A, ⨆ θ : P, L d θ) = 1 := by
    apply le_antisymm
    · let d : A := ⟨fun _ => 0, measurable_const⟩
      refine (iInf_le (fun h : A => ⨆ θ : P, L h θ) d).trans (iSup_le ?_)
      intro θ
      have ht : θ.val ^ 2 ≤ 1 := by
        have h := abs_le.mpr (show -(1 : ℝ) ≤ θ.val ∧ θ.val ≤ 1 from θ.property)
        simpa using (sq_le_sq.mpr (show |θ.val| ≤ |(1 : ℝ)| by simpa using h))
      have hi : ENNReal.ofReal (θ.val ^ 2) ≤ 1 := by
        simpa using (ENNReal.ofReal_le_ofReal ht)
      simpa [L, d, μ, lintegral_const] using hi
    · apply le_iInf
      intro d
      let thetaPlus : P := ⟨1, by norm_num [P]⟩
      let thetaMinus : P := ⟨-1, by norm_num [P]⟩
      let top : ℝ≥0∞ := ⨆ θ : P, L d θ
      have hp : L d thetaPlus ≤ top := le_iSup (L d) thetaPlus
      have hm : L d thetaMinus ≤ top := le_iSup (L d) thetaMinus
      have hmplus : Measurable (fun z => ENNReal.ofReal ((d.val z - (1 : ℝ)) ^ 2)) :=
        ENNReal.measurable_ofReal.comp ((d.property.sub_const 1).pow_const 2)
      have hsum : (2 : ℝ≥0∞) ≤ L d thetaPlus + L d thetaMinus := by
        change (2 : ℝ≥0∞) ≤ (∫⁻ z, ENNReal.ofReal ((d.val z - 1) ^ 2) ∂μ) +
          ∫⁻ z, ENNReal.ofReal ((d.val z - (-1)) ^ 2) ∂μ
        rw [← lintegral_add_left hmplus]
        have hi : (∫⁻ _ : ℝ, (2 : ℝ≥0∞) ∂μ) = 2 := by simp [lintegral_const, μ]
        rw [← hi]
        apply lintegral_mono
        intro z
        change (2 : ℝ≥0∞) ≤ ENNReal.ofReal ((d.val z - 1) ^ 2) + ENNReal.ofReal ((d.val z - (-1)) ^ 2)
        rw [← ENNReal.ofReal_add (sq_nonneg (d.val z - 1)) (sq_nonneg (d.val z - (-1)))]
        have h : (2 : ℝ) ≤ (d.val z - 1) ^ 2 + (d.val z - (-1)) ^ 2 :=
          by nlinarith [sq_nonneg (d.val z)]
        simpa using ENNReal.ofReal_le_ofReal h
      change 1 ≤ top
      by_contra! H
      have ht : top ≠ ∞ := (H.trans (by norm_num : (1 : ℝ≥0∞) < ∞)).ne
      have he : (2 : ℝ≥0∞) ≤ top + top := hsum.trans (add_le_add hp hm)
      have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ht, ht⟩) he
      rw [ENNReal.toReal_add ht ht] at hr
      have hlt := (ENNReal.toReal_lt_toReal ht (by norm_num : (1 : ℝ≥0∞) ≠ ∞)).2 H
      norm_num at hr hlt
      linarith
  rw [he, ENNReal.toReal_one]

end Paper