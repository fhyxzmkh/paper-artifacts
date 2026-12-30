import Paper.Targets
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Paper

theorem normalMinimax_zero : normalMinimax 0 = 1 := by
  let θp : Set.Icc (-1 : ℝ) 1 := ⟨1,by constructor <;> norm_num⟩
  let θm : Set.Icc (-1 : ℝ) 1 := ⟨-1,by constructor <;> norm_num⟩
  let P := gaussianReal 0 1
  have hu : (⨅ d : {d : ℝ → ℝ // Measurable d},
      ⨆ θ : Set.Icc (-1 : ℝ) 1, ∫⁻ z, ENNReal.ofReal ((d.val z-θ.val)^2) ∂P) = 1 := by
    apply le_antisymm
    · refine iInf_le_of_le ⟨fun _ => 0,measurable_const⟩ ?_
      refine iSup_le (fun θ => ?_)
      have hθ : |θ.val| ≤ 1 := abs_le.mpr θ.property
      have hθ₂ := (sq_le_sq₀ (abs_nonneg θ.val) (by norm_num : (0 : ℝ) ≤ 1)).mpr hθ
      rw [sq_abs] at hθ₂
      have hle (z : ℝ) : ENNReal.ofReal (((⟨fun _ => (0:ℝ),measurable_const⟩ :
          {d : ℝ → ℝ // Measurable d}).val z - θ.val)^2) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by simpa using hθ₂)
      exact (lintegral_mono (μ := P) hle).trans_eq (by simp [P])
    · refine le_iInf (fun d => ?_)
      let L (θ : Set.Icc (-1 : ℝ) 1) := ∫⁻ z, ENNReal.ofReal ((d.val z - θ.val)^2) ∂P
      let S := ⨆ θ, L θ
      have hp : L θp ≤ S := le_iSup L θp
      have hm : L θm ≤ S := le_iSup L θm
      have hmeas : Measurable fun z => ENNReal.ofReal ((d.val z - (θp : ℝ))^2) :=
        (d.property.sub_const _ |>.pow_const 2).ennreal_ofReal
      have hmin : (2 : ℝ≥0∞) ≤ L θp + L θm := by
        unfold L
        rw [← lintegral_add_left hmeas]
        have hh (z : ℝ) : (2 : ℝ≥0∞) ≤
            ENNReal.ofReal ((d.val z - (θp : ℝ))^2) + ENNReal.ofReal ((d.val z - (θm : ℝ))^2) := by
          rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat]
          exact ENNReal.ofReal_le_ofReal (by dsimp [θp,θm]; nlinarith only [sq_nonneg (d.val z)])
        have H := lintegral_mono (μ := P) hh
        simpa [P] using H
      have hh := hmin.trans (add_le_add hp hm)
      change (1 : ℝ≥0∞) ≤ S
      by_contra! h
      have H := ENNReal.add_lt_add h h
      norm_num at H
      exact (not_lt_of_ge hh) H
  unfold normalMinimax
  simp only [zero_mul]
  change (⨅ d : {d : ℝ → ℝ // Measurable d}, ⨆ θ : Set.Icc (-1 : ℝ) 1,
    ∫⁻ z, ENNReal.ofReal ((d.val z-θ.val)^2) ∂P).toReal = 1
  rw [hu, ENNReal.toReal_one]

end Paper
