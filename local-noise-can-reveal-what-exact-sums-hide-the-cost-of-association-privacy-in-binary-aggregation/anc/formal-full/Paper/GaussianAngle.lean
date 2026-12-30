import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Set MeasureTheory

set_option autoImplicit false

namespace Paper

/-- In the right half-plane, a rotated negative half-plane cuts out one angular interval. -/
theorem cos_pos_rotated_sin_neg_iff {θ α : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi)
    (ha0 : 0 ≤ α) (ha1 : α ≤ Real.pi / 2) :
    0 < Real.cos θ ∧ Real.sin (θ - α) < 0 ↔ θ ∈ Ioo (-(Real.pi / 2)) α := by
  have hc : 0 < Real.cos θ ↔ θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · by_contra! hle
        rcases eq_or_lt_of_le hle with he | hl
        · rw [he, Real.cos_neg, Real.cos_pi_div_two] at h
          exact (lt_irrefl 0) h
        · have hn := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -θ) (by linarith)
            (by linarith [hθ.1, Real.pi_pos])
          rw [Real.cos_neg] at hn
          exact (not_lt_of_ge h.le) hn
      · by_contra! hle
        rcases eq_or_lt_of_le hle with he | hl
        · rw [← he, Real.cos_pi_div_two] at h
          exact (lt_irrefl 0) h
        · exact (not_lt_of_ge h.le)
            (Real.cos_neg_of_pi_div_two_lt_of_lt hl (by linarith [hθ.2, Real.pi_pos]))
    · exact Real.cos_pos_of_mem_Ioo
  constructor
  · rintro ⟨hcos, hsin⟩
    have hi := hc.1 hcos
    exact ⟨hi.1, by
      by_contra! hh
      exact (not_lt_of_ge (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [hi.2, Real.pi_pos]))) hsin⟩
  · intro h
    refine ⟨hc.2 ⟨h.1, h.2.trans_le ha1⟩, ?_⟩
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [h.2]) (by linarith [h.1])

theorem rightLowerGaussianAngle_set {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    {θ ∈ Ioo (-Real.pi) Real.pi | 0 < Real.cos θ ∧
      -r * Real.cos θ + Real.sqrt (1 - r ^ 2) * Real.sin θ < 0} =
      Ioo (-(Real.pi / 2)) (Real.arcsin r) := by
  have ha0 : 0 ≤ Real.arcsin r := Real.arcsin_nonneg.2 hr0
  have ha1 := Real.arcsin_le_pi_div_two r
  have hs (θ : ℝ) : -r * Real.cos θ + Real.sqrt (1 - r ^ 2) * Real.sin θ =
      Real.sin (θ - Real.arcsin r) := by
    rw [Real.sin_sub, Real.cos_arcsin, Real.sin_arcsin (by linarith) hr1]
    ring
  ext θ
  change (θ ∈ Ioo (-Real.pi) Real.pi ∧ 0 < Real.cos θ ∧
    -r * Real.cos θ + Real.sqrt (1 - r ^ 2) * Real.sin θ < 0) ↔ _
  rw [hs]
  constructor
  · rintro ⟨hθ, hcos, hsin⟩
    exact (cos_pos_rotated_sin_neg_iff hθ ha0 ha1).1 ⟨hcos, hsin⟩
  · intro h
    have hθ : θ ∈ Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, ha1, Real.pi_pos]⟩
    exact ⟨hθ, (cos_pos_rotated_sin_neg_iff hθ ha0 ha1).2 h⟩

theorem rightLowerGaussianAngle_volume {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    volume {θ ∈ Ioo (-Real.pi) Real.pi | 0 < Real.cos θ ∧
      -r * Real.cos θ + Real.sqrt (1 - r ^ 2) * Real.sin θ < 0} =
      ENNReal.ofReal (Real.pi / 2 + Real.arcsin r) := by
  rw [rightLowerGaussianAngle_set hr0 hr1, Real.volume_Ioo]
  congr 1
  ring

end Paper
