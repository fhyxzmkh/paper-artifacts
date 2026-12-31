import V8Math.OddFourth
import V8Math.ProjectionResidual
import V8Math.ProjectionUse

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {B : κ → Option ι → ℝ}

theorem fourth_numeric {x y z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 19*pairScoreVariance)
    (hy : y ≤ 4.35) (hz : 0 ≤ z) (h : z^2 ≤ x^2+2*z*y) : z < 9 := by
  have he : x ≤ 19*0.060094 := by linarith only [hx',pairScoreVariance_band.2]
  by_contra! h9
  linarith only [pow_le_pow_left₀ hx he 2,mul_le_mul_of_nonneg_left hy hz,h,h9,sq_nonneg (z-9)]

theorem projectedSum_fourth (ho : OrthoRows B) (hl : ∀ i, leverage B (some i) ≤ 1/2)
    (hr : reportTrace B ≤ 19) :
    √(∫ x, projectedSum B x^4 ∂gaussianRows κ) < 9 := by
  obtain ⟨h2,h4⟩ := projectedSum_fourLp ho hl
  have h := gaussian_odd_fourth (projectedSum_cont B) (projectedSum_odd B) h4
    (projectedSum_gradient hl) (scoreGradient_cont B) (scoreGradient_lp ho hl)
  have hs := score_projection_19 ho hl hr (projectedSum_score ho hl) h2
  apply fourth_numeric (integral_nonneg (fun _ => sq_nonneg _)) hs
    (scoreGradient_bound ho hl hr).le (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (integral_nonneg (fun _ => by positivity))]
  exact h

theorem projectedScore_fourth (ho : OrthoRows B) (hl : ∀ i, leverage B (some i) ≤ 1/2)
    (hr : reportTrace B ≤ 19) {A : (κ → ℝ) → ℝ} (ha : IsProjectedScore B A)
    (hi : MemLp A 2 (gaussianRows κ)) :
    (∫ z, A z^4 ∂gaussianRows κ) ≤ 81 := by
  have he := projectedScore_formula ho hl ha (hi.integrable (by norm_num))
  have hh := projectedSum_fourth ho hl hr
  have hx : (fun z => A z ^4) =ᵐ[gaussianRows κ] fun z => projectedSum B z ^4 :=
    he.mono fun _ h => congrArg (fun x : ℝ => x^4) h
  rw [integral_congr_ae hx]
  exact (Real.sqrt_le_iff.mp hh.le).2.trans_eq (by norm_num)

/-- All three estimates of (capbounds) on the same output law and score. -/
theorem cap_projection : CapProjectionClaim := by
  intro ι κ _ _ B t ho hl hr ht he
  have hp : |t| = t := abs_of_pos ht
  have hn : |-t| = t := by rw [abs_neg,hp]
  have hu : |t| ≤ 1 := by linarith
  have hv : |-t| ≤ 1 := by linarith
  obtain ⟨L₁,d₁,i₁,c₁⟩ := likelihood_exists ho hu
  obtain ⟨L₂,d₂,i₂,c₂⟩ := likelihood_exists ho hv
  obtain ⟨A,ha,h2,h4,_⟩ := projectedScore_exists ho
  have h₁ : 0 < |t| := by linarith
  have h₂ : 0 < |-t| := by linarith
  have g₁ : |t| ≤ 0.01 := by linarith
  have g₂ : |-t| ≤ 0.01 := by linarith
  refine ⟨L₁,L₂,A,d₁,d₂,ha,i₁,i₂,h2,h4,?_,?_,?_,?_,projectedScore_fourth ho hl hr ha h2⟩
  · simpa only [hp] using likelihood_bound ho hl h₁ g₁ d₁ i₁ c₁
  · simpa only [hn] using likelihood_bound ho hl h₂ g₂ d₂ i₂ c₂
  · exact likelihood_residual ho hl hr h₁ g₁ i₁ c₁ ha h2
  · simpa only [neg_mul,sub_neg_eq_add,Even.neg_pow (by decide : Even 4)] using
      likelihood_residual ho hl hr h₂ g₂ i₂ c₂ ha h2

/-- The lower bound covers all randomized fixed designs in both parameter ranges. -/
theorem cap_lower : CapLowerClaim := cap_lower_of_projection cap_projection

end
end V8.RealModel
