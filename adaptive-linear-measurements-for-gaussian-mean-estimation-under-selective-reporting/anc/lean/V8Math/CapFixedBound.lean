import V8Math.MarginalLikelihood

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def projectionCost (b : κ → ι → ℝ) (x : ℝ) :=
  (1+capPert x)^(∑ i, leverage (zRows b) (some i)) - 1

theorem projectionCost_le {b : κ → ι → ℝ} (ho : OrthoRows b)
    {x : ℝ} (hx : 0 < x) {p : ℕ} (hp : 1 ≤ p) (hk : Fintype.card κ ≤ p) :
    projectionCost b x ≤
      (1+capPert x)^(((p-1:ℕ):ℝ) + 100*capSquare x*(commonScale b x)^2) - 1 := by
  rw [projectionCost,zRows_trace ho,commonScale,(rotation_scale x hx ho).1,
    Nat.cast_sub hp,Nat.cast_one]
  exact sub_le_sub (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (capPert_nonneg x))
    (by gcongr)) le_rfl

/-- Explicit reduction from the projected likelihood bounds to the risk of
    the original, unrotated fixed decision rule under the common prior. -/
theorem cap_fixed_bound_of_moments {x E M₀ M g : ℝ} {p : ℕ} (h : CapRange p E M₀ g)
    (hx : 0 < x) (he : x ≤ E) (hs : SamplingPrice x (Fintype.card ι) M)
    {b : κ → ι → ℝ} (ho : OrthoRows b) (hk : Fintype.card κ ≤ p)
    {δ : (κ → ℝ) → ℝ} (hm : Measurable δ) (hb : ∀ w, δ w ∈ Icc (-1:ℝ) 1)
    {P : Measure (κ → ℝ)} [IsProbabilityMeasure P] {L₁ L₂ a : (κ → ℝ) × ℝ → ℝ}
    (h₁ : ProjectedDensity (jointObservation b) (signInput ι x) (P.prod standardG) L₁)
    (h₂ : ProjectedDensity (jointObservation b) (signInput ι (-x)) (P.prod standardG) L₂)
    (hl₁ : MemLp L₁ 2 (P.prod standardG)) (hl₂ : MemLp L₂ 2 (P.prod standardG))
    (ha : MemLp a 2 (P.prod standardG)) (h4 : Integrable (fun z => a z^4) (P.prod standardG))
    (hd₁ : (∫ z, (marginalL L₁ z - 1)^2 ∂P) ≤ projectionCost b x)
    (hd₂ : (∫ z, (marginalL L₂ z - 1)^2 ∂P) ≤ projectionCost b x)
    (hr₁ : (∫ z, (L₁ z - 1 - a z)^2 ∂P.prod standardG) ≤ 64*x^4)
    (hr₂ : (∫ z, (L₂ z - 1 + a z)^2 ∂P.prod standardG) ≤ 64*x^4)
    (hA : (∫ z, a z^4 ∂P.prod standardG) ≤ 81*x^4) :
    capL p (Fintype.card ι) x M + 1/10^18 ≤ signAverage x (fixedOutput b δ) := by
  obtain ⟨_,hE,_,_,hp,_,_⟩ := capRange_conditions h
  have he1 : x ≤ 1 := by linarith
  obtain ⟨hw,hf⟩ := half_memLp hl₁ hl₂
  obtain ⟨ic,hc⟩ := signAverage_projection ho hm hb hx he1 h₁ h₂ hl₁ hl₂
  obtain ⟨id',hd⟩ := marginalD_le hl₁ hl₂ hd₁ hd₂
  obtain ⟨ia,ha'⟩ := marginal_fourth_le ha h4
  have hR := half_residual_bound hl₁ hl₂ ha hr₁ hr₂
  have hD := hd.trans (projectionCost_le ho hx (by omega : 1 ≤ p) hk)
  have hnn := ae_of_all (P.prod standardG) (half_domination h₁.2.1 h₂.2.1)
  have hv := rotation_scale x hx ho
  apply le_trans _ hc
  exact cap_likelihood_comparison h hx he (by positivity) hs hv.2
    (hv.1.trans_le (atten_sq_le b)) hw hf ha hnn id' ia ic hD hR (ha'.trans hA)

end
end V8.RealModel
