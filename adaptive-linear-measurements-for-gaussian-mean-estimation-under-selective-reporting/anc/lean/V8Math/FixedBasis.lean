import V8Math.RowBasis
import V8Math.FixedPrior

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]

/-- Decode the original answers from an orthonormal basis for their span. -/
theorem fixedOutput_transfer {a : κ → ι → ℝ} {b : ρ → ι → ℝ} (he : SameRowSpace a b)
    {δ : (κ → ℝ) → ℝ} (hm : Measurable δ) (hb : ∀ r, δ r ∈ Icc (-1:ℝ) 1) :
    ∃ ψ : (ρ → ℝ) → ℝ, Measurable ψ ∧ (∀ r, ψ r ∈ Icc (-1:ℝ) 1) ∧
      fixedOutput a δ = fixedOutput b ψ := by
  have hh (j : κ) : ∃ w, rowMix b w = a j := by
    change a j ∈ Set.range (rowMix b)
    rw [← show Set.range (rowMix a) = Set.range (rowMix b) from he]
    exact row_mem_mix a j
  choose w hw using hh
  refine ⟨fixedOutput w δ, fixedOutput_meas w hm, fun _ => hb _,?_⟩
  funext y
  apply congrArg δ
  funext j
  rw [← rowRead_mix,hw]

theorem cap_lower_from_orthogonal
    (h : ∀ (n p : ℕ) (x E M g : ℝ), CapRange p E M g →
      0.001 ≤ x → x ≤ E → M ≤ (n+48:ℝ)*x^2 →
      ∀ k ≤ p, ∀ b : Fin k → CapSite n → ℝ, OrthoRows b →
      (∀ i, leverage b i ≤ 1/2) → ∀ ψ : (Fin k → ℝ) → ℝ, Measurable ψ →
      (∀ r, ψ r ∈ Icc (-1:ℝ) 1) →
      capL p (n+48) x M + 1/10^18 ≤ signAverage x (fixedOutput b ψ)) :
    CapLowerClaim := by
  apply cap_lower_from_sign
  intro n p x E M g hr hx he hs a ha δ hm hb
  obtain ⟨k,hk,b,ho,heq⟩ := exists_ortho_rows a
  rw [Fintype.card_fin] at hk
  obtain ⟨ψ,hψ,hψb,eq⟩ := fixedOutput_transfer heq hm hb
  rw [eq]
  have hl := (halfCap_iff_leverage ho).mp ((halfCap_congr heq).mp ha)
  exact h n p x E M g hr hx he hs k hk b ho hl ψ hψ hψb

end
end V8.RealModel
