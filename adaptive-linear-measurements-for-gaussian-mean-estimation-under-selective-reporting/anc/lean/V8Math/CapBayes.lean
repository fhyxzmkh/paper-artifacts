import V8Math.AverageGain
import V8Math.RotationTrace

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {P : Measure (κ → ℝ)} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem signRisk_projection {b : κ → ι → ℝ} (ho : OrthoRows b)
    {δ : (κ → ℝ) → ℝ} (hm : Measurable δ) (hb : ∀ w, δ w ∈ Icc (-1:ℝ) 1)
    {x s : ℝ} (hx : 0 < x) (he : x ≤ 1) (hs : |s*x| = x)
    {L : (κ → ℝ) × ℝ → ℝ}
    (hL : ProjectedDensity (jointObservation b) (signInput ι (s*x)) (P.prod standardG) L) :
    let c := commonDecoder b x δ
    let v := commonScale b x
    Integrable (fun z => signImprovement s v c z * L z) (P.prod standardG) ∧
    capSquare x * (1+(1-capSquare x)*v^2 -
      ∫ z, signImprovement s v c z * L z ∂P.prod standardG) ≤
        signRisk (s*x) (fixedOutput b δ) := by
  have hc : Measurable (commonDecoder b x δ) := (commonDecision_meas b hm).div_const _
  obtain ⟨hi,hg⟩ := sign_improvement_integral b hm hb hx (hs.le.trans he)
  obtain ⟨hi',he'⟩ := density_change_variables (jointObservation_meas b) hL
    (signImprovement_meas s (commonScale b x) hc) hi
  refine ⟨hi',?_⟩
  rw [hg,he',mul_sub]
  exact sub_le_sub (residual_baseline ho hx he hs) le_rfl

/-- A version of the Bayes lower bound that applies directly to the given
    decision function. No posterior-optimal decision needs to be selected. -/
theorem signAverage_projection {b : κ → ι → ℝ} (ho : OrthoRows b)
    {δ : (κ → ℝ) → ℝ} (hm : Measurable δ) (hb : ∀ w, δ w ∈ Icc (-1:ℝ) 1)
    {x : ℝ} (hx : 0 < x) (he : x ≤ 1) {L₁ L₂ : (κ → ℝ) × ℝ → ℝ}
    (h₁ : ProjectedDensity (jointObservation b) (signInput ι x) (P.prod standardG) L₁)
    (h₂ : ProjectedDensity (jointObservation b) (signInput ι (-x)) (P.prod standardG) L₂)
    (hl₁ : MemLp L₁ 2 (P.prod standardG)) (hl₂ : MemLp L₂ 2 (P.prod standardG)) :
    let gain := decoderGain (commonHalf L₁ L₂) (signedHalf L₁ L₂) (commonDecoder b x δ)
      (commonScale b x)
    Integrable gain P ∧
    capSquare x * (1+(1-capSquare x)*(commonScale b x)^2 - ∫ z, gain z ∂P) ≤
      signAverage x (fixedOutput b δ) := by
  obtain ⟨i₁,r₁⟩ := signRisk_projection ho hm hb hx he
    (s := 1) (by simp [abs_of_pos hx]) (P := P) (L := L₁) (by simpa using h₁)
  obtain ⟨i₂,r₂⟩ := signRisk_projection ho hm hb hx he
    (s := -1) (by simp [abs_of_pos hx]) (P := P) (L := L₂) (by simpa using h₂)
  obtain ⟨hi,eq⟩ := expected_averagedGain hl₁ hl₂ i₁ i₂
  refine ⟨hi,?_⟩
  rw [eq,signAverage]
  rw [one_mul] at r₁
  rw [neg_one_mul] at r₂
  linarith only [r₁,r₂]

end
end V8.RealModel
