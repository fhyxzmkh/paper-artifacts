import Paper.MaskFeedbackEnergy
import Paper.Table3BinomialTail

set_option autoImplicit false

namespace Paper

variable {T m h : ℕ}

/-- The squared leakage bound used in Appendix C.1, retaining the rational upper tail. -/
theorem table3_leakage_bound_squared_of_energy (hm : 0 < m) (q : MaskLaw T) (μ : Fin T → ℝ)
    (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1)
    (hμfair : ∀ t, μ t ≤ 1 - (1 / 7 : ℝ))
    (hbox : ∀ u, (1 / 7 : ℝ) ≤ q.density u)
    (hmom : ∀ I : Finset (Fin T), I.card ≤ h → q.moment I = ∏ t ∈ I, μ t)
    (C : ℝ) (hC : uniformMean (fun u => (q.density u - (productMask μ hμ).density u)^2) ≤ C) :
    (Dfb q (m + 1))^2 ≤
      (((m + 1 : ℕ) : ℝ)^2) * C *
          (((2 : ℝ) ^ (m / 56 : ℕ))⁻¹ + (14 / (m : ℝ))^(h + 1)) :=
  productMask_feedback_squared_of_energy (by norm_num : (0 : ℝ) < 1 / 7) (by norm_num) q μ hμ
    hμfair hbox hmom C hC _ (ScalarRisk.binomialNegativeMoment_one_seventh hm (h + 1))

end Paper
