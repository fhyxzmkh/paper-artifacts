import Paper.FiniteRiskCertificate

set_option autoImplicit false

namespace Paper

open ScalarRisk

/-- The two endpoints of the finite Bayes risk sandwich at the stated private channel gain. -/
noncomputable def frontierPosteriorRisks (n : ℕ) (g : ℝ) (p : Fin (n + 1) → ℚ) : ℝ × ℝ :=
  let π r := (p r : ℝ)
  let m := scalarMass n g
  let θ := scalarTarget n
  let d := posteriorMean π m θ (fun _ => 1 / 2)
  (priorError π m θ d, worstError m θ d)

def FrontierRiskBounds (n : ℕ) (g : ℝ) (p : Fin (n+1) → ℚ) (lo hi : ℝ) : Prop :=
  let v := frontierPosteriorRisks n g p
  lo ≤ v.1 ∧ v.1 ≤ Rn n g ∧ Rn n g ≤ v.2 ∧ v.2 ≤ hi

theorem frontierRisk_round_upper {n : ℕ} {g lo hi a b : ℝ} {p : Fin (n+1) → ℚ}
    (h : FrontierRiskBounds n g p lo hi) (ha : a < lo) (hb : hi < b) :
    (frontierPosteriorRisks n g p).2 ∈ Set.Ioo a b := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  exact ⟨ha.trans_le (h₁.trans (h₂.trans h₃)), h₄.trans_lt hb⟩

theorem frontierRisk_gap {n : ℕ} {g lo hi ε : ℝ} {p : Fin (n+1) → ℚ}
    (h : FrontierRiskBounds n g p lo hi) (hε : hi - lo < ε) :
    (frontierPosteriorRisks n g p).2 - (frontierPosteriorRisks n g p).1 < ε := by
  obtain ⟨h₁,_,_,h₄⟩ := h
  exact (sub_le_sub h₄ h₁).trans_lt hε

end Paper

