import V8Math.OrderExtremal
import V8Math.OrderVarianceScale

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 200000

namespace V8.RealModel
noncomputable section
namespace Ranks

private theorem excess_bound_from_scaled {f : ℝ → ℝ} {τ t B : ℝ} (ht : 0 < t)
    (h : (∫ x, (t*excess f τ x)^2 ∂uniformCoin) ≤ B*τ) :
    (∫ x, excess f τ x^2 ∂uniformCoin) ≤ (B*τ)/t^2 := by
  simp_rw [mul_pow] at h
  rw [integral_const_mul] at h
  apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
  simpa only [mul_comm] using h

theorem near_bias_variance {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ η : ℝ, 0 < η ∧ ∃ T : ℝ, ∀ {n : ℕ} {ε t μ : ℝ} {P : Measure ℝ}
      (_z : Zone n ε t), T ≤ t → InBand μ ε P →
        let τ := cutoff t ε n
        let f := rightQuantile (centeredLaw P μ) τ
        let g := leftQuantile (centeredLaw P μ) τ
        t*(envelopeBias n ε t - |∫ y, tailMidpoint (ranks t ε) f g y ∂uniformSample n|) ≤ η →
        variance (tailMidpoint (ranks t ε) f g) (uniformSample n) ≤
          (1+ξ)/((ranks t ε:ℝ)*t^2) := by
  obtain ⟨η,hη,T,h⟩ := near_bias_excess hξ
  let B := 1+ξ/2
  let Δ := sqrt (1+ξ)-sqrt B
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hΔ : 0 < Δ := sub_pos.mpr (Real.sqrt_lt_sqrt hB (by dsimp [B]; linarith))
  refine ⟨η,hη,max T (36/Δ),?_⟩
  intro n ε t μ P z ht hp τ f g hnear
  have htf := z.tp
  have hnear' := (le_div_iff₀ htf).mpr (by simpa only [mul_comm] using hnear)
  obtain ⟨hu,hv⟩ := h z ((le_max_left _ _).trans ht) hp hnear'
  let k : ℝ := ranks t ε
  have hk : 0 < k := z.cut.kp
  have hf : LogLip f (6/t) := z.rightQuantile_logLip (centeredLaw_band hp)
  have hg : LogLip g (6/t) := z.leftQuantile_logLip (centeredLaw_band hp)
  have hU := excess_bound_from_scaled htf hu
  have hV := excess_bound_from_scaled htf hv
  have hproxy : variance (midpointProxy (ranks t ε) τ f g) (uniformSample n) ≤ B/(k*t^2) := by
    apply (midpointProxy_variance_le z.cut (z.tau_small.trans (by norm_num)) hf hg).trans
    calc
      _ ≤ (n/(4*k^2))*(((2+ξ)*τ)/t^2+((2+ξ)*τ)/t^2) :=
        mul_le_mul_of_nonneg_left (add_le_add hU hV) (by positivity)
      _ = ((1+ξ/2)*((n:ℝ)*τ))/(k^2*t^2) := by field_simp; ring
      _ = B/(k*t^2) := by
        have hs : k = n*τ := z.cut.size
        rw [← hs]
        dsimp [B]
        field_simp
  apply (z.midpoint_variance_scale hf hg hB hproxy).trans
  have hd₁ : 36/Δ ≤ t := (le_max_right _ _).trans ht
  have hd₂ : 36/t ≤ Δ := (div_le_iff₀ htf).mpr (by
    simpa only [mul_comm] using (div_le_iff₀ hΔ).mp hd₁)
  have hd₃ : sqrt B+36/t ≤ sqrt (1+ξ) := by dsimp [Δ] at hd₂; linarith only [hd₂]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (pow_le_pow_left₀ (by positivity) hd₃ 2).trans_eq (Real.sq_sqrt (by positivity))

end Ranks
end
end V8.RealModel

