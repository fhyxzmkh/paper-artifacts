import V8Math.CapGap

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace V8.RealModel
noncomputable section

/-- Full-band assertion of Appendix A, stated for the implemented estimator.
    The pilot has size n, so that N=n+48. -/
def CapUpperClaim : Prop :=
  ∀ (n : ℕ) (ε : ℝ), 0.001 ≤ ε → ε ≤ 0.01 → 100 ≤ (n+48:ℝ)*ε^2 →
  ∀ μ ∈ Icc (-1:ℝ) 1, ∀ p : Measure ℝ, InBand μ ε p →
    clippedSiteMSE n ε μ p ≤ capU (n+48) ε

/-- Lower bound of Appendix C over every randomized fixed design, with
    E and M specified by the theorem row. -/
def CapLowerClaim : Prop :=
  ∀ (n p : ℕ) (ε E M g : ℝ), CapRange p E M g →
  0.001 ≤ ε → ε ≤ E → M ≤ (n+48:ℝ)*ε^2 →
    capL p (n+48) ε M ≤ cappedFixed n p ε

/-- End-to-end statement for the type-labelled sample and slots, including
    the pair-only interface. The two analytic claims above remain separate
    proof obligations, not fields or hypotheses of this statement. -/
def CapStatement : Prop :=
  ∀ (n p : ℕ) (ε E M g : ℝ), CapRange p E M g →
  0.001 ≤ ε → ε ≤ E → M ≤ (n+48:ℝ)*ε^2 →
    g * capScale ε < cappedFixed n p ε - cappedTwo17 n ε ∧
    (∀ f : Fin n → Fin n, Function.Involutive f → (∀ i, f i ≠ i) →
       g * capScale ε < pairFixed f p ε - pairTwo17 f ε)

theorem cap_upper_reduce {n : ℕ} {ε U : ℝ} (he : 0 ≤ ε)
    (h : ∀ μ ∈ Icc (-1:ℝ) 1, ∀ p : Measure ℝ, InBand μ ε p →
      clippedSiteMSE n ε μ p ≤ U) : capProcedureWorst n ε ≤ U := by
  rw [← capProcedure_worst noSeed]
  apply csSup_le (planLosses_nonempty _ _ he)
  rintro _ ⟨μ,hμ,p,hp,rfl⟩
  let _ : IsProbabilityMeasure p := hp.1
  rw [capProcedure_loss]
  exact h μ hμ p hp

/-- Conditional logical assembly. The proof inventory tracks the two premises
    separately and does not count this implication as Theorem 1. -/
theorem cap_assemble (hu : CapUpperClaim) (hl : CapLowerClaim) : CapStatement := by
  intro n p ε E M g h hx he hs
  have hn := cap_enough_reports h (by positivity : (0:ℝ) ≤ (n:ℝ) + 48) hx he hs
  have hn' : 2 ≤ n := by
    have ha : (2:ℝ) ≤ (n:ℝ) := by linarith
    exact_mod_cast ha
  obtain ⟨_,hE,hM,_⟩ := capRange_conditions h
  have h0 : 0 ≤ ε := by linarith
  have hu' := cap_upper_reduce h0 (hu n ε hx (he.trans hE) (hM.trans hs))
  have hl' := hl n p ε E M g h hx he hs
  have hstrict := cap_uniform_gap h (by positivity : (0:ℝ) ≤ (n:ℝ)+48) hx he hs
  have hc : g * capScale ε < cappedFixed n p ε - capProcedureWorst n ε :=
    hstrict.trans_le (sub_le_sub hl' hu')
  constructor
  · exact hc.trans_le (sub_le_sub le_rfl (cappedTwo17_le_procedure hn' ε))
  · intro f _ hf
    exact hc.trans_le (sub_le_sub (cappedFixed_le_pairFixed hf p ε) (pairTwo17_le_procedure f ε))

end
end V8.RealModel
