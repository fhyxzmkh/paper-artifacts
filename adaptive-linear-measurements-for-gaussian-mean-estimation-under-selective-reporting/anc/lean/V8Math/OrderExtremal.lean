import V8Math.OrderNearBias
import V8Math.OrderMidpoint

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 200000

namespace V8.RealModel
noncomputable section
namespace Ranks

def envelopeBias (n : ℕ) (ε t : ℝ) : ℝ :=
  (rankMean n (ranks t ε) (gaussianEnvelope (1+ε) (cutoff t ε n)) -
    rankMean n (ranks t ε) (gaussianEnvelope (1-ε) (cutoff t ε n)))/2

theorem near_bias_excess {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ η : ℝ, 0 < η ∧ ∃ T : ℝ, ∀ {n : ℕ} {ε t μ : ℝ} {P : Measure ℝ}
      (_z : Zone n ε t), T ≤ t → InBand μ ε P →
        let τ := cutoff t ε n
        let f := rightQuantile (centeredLaw P μ) τ
        let g := leftQuantile (centeredLaw P μ) τ
        envelopeBias n ε t - |∫ y, tailMidpoint (ranks t ε) f g y ∂uniformSample n| ≤ η/t →
        (∫ x, (t*excess f τ x)^2 ∂uniformCoin) ≤ (2+ξ)*τ ∧
        (∫ x, (t*excess g τ x)^2 ∂uniformCoin) ≤ (2+ξ)*τ := by
  obtain ⟨η₀,hη₀,T,h⟩ := excess_near_envelope_uniform hξ
  refine ⟨η₀/2,by positivity,T,?_⟩
  intro n ε t μ P z hT hp τ f g hnear
  let k := ranks t ε
  let p := gaussianEnvelope (1+ε) τ
  let q := gaussianEnvelope (1-ε) τ
  have hB := centeredLaw_band hp
  have hf : LogLip f (6/t) := z.rightQuantile_logLip hB
  have hg : LogLip g (6/t) := z.leftQuantile_logLip hB
  have hq : LogLip q (6/t) := z.lowerEnvelope_logLip
  have hpr : LogLip p (6/t) := z.upperEnvelope_logLip
  have hqf (x : ℝ) (hx : 0 < x) : q x ≤ f x := (z.centered_quantile_envelopes hp hx).1.1
  have hfp (x : ℝ) (hx : 0 < x) : f x ≤ p x := (z.centered_quantile_envelopes hp hx).1.2
  have hqg (x : ℝ) (hx : 0 < x) : q x ≤ g x := (z.centered_quantile_envelopes hp hx).2.1
  have hgp (x : ℝ) (hx : 0 < x) : g x ≤ p x := (z.centered_quantile_envelopes hp hx).2.2
  have hqf' := rankMean_mono z.cut hq hf hqf
  have hfp' := rankMean_mono z.cut hf hpr hfp
  have hqg' := rankMean_mono z.cut hq hg hqg
  have hgp' := rankMean_mono z.cut hg hpr hgp
  rw [tailMidpoint_mean z.cut hf hg] at hnear
  change (rankMean n k p-rankMean n k q)/2-
    |(rankMean n k f-rankMean n k g)/2| ≤ η₀/2/t at hnear
  let F := rankMean n k f
  let G := rankMean n k g
  let U := rankMean n k p
  let L := rankMean n k q
  change L ≤ F at hqf'
  change F ≤ U at hfp'
  change L ≤ G at hqg'
  change G ≤ U at hgp'
  change (U-L)/2-|(F-G)/2| ≤ η₀/2/t at hnear
  have ht := z.tp
  have hup : 1+ε ∈ Icc (1-ε) (1+ε) := ⟨by linarith [z.sel.1],le_rfl⟩
  have hdn : 1-ε ∈ Icc (1-ε) (1+ε) := ⟨le_rfl,by linarith [z.sel.1]⟩
  rcases le_total G F with hgf | hfg
  · rw [abs_of_nonneg (by linarith only [hgf])] at hnear
    have hb := (le_div_iff₀ ht).mp hnear
    refine ⟨h z hT hup hf (Or.inl hfp) ?_,h z hT hdn hg (Or.inr hqg) ?_⟩
    · change t*|U-F| ≤ η₀
      rw [abs_of_nonneg (sub_nonneg.mpr hfp')]
      nlinarith only [hb,mul_nonneg ht.le (sub_nonneg.mpr hqg')]
    · change t*|L-G| ≤ η₀
      rw [abs_of_nonpos (sub_nonpos.mpr hqg')]
      nlinarith only [hb,mul_nonneg ht.le (sub_nonneg.mpr hfp')]
  · rw [abs_of_nonpos (by linarith only [hfg])] at hnear
    have hb := (le_div_iff₀ ht).mp hnear
    refine ⟨h z hT hdn hf (Or.inr hqf) ?_,h z hT hup hg (Or.inl hgp) ?_⟩
    · change t*|L-F| ≤ η₀
      rw [abs_of_nonpos (sub_nonpos.mpr hqf')]
      nlinarith only [hb,mul_nonneg ht.le (sub_nonneg.mpr hgp')]
    · change t*|U-G| ≤ η₀
      rw [abs_of_nonneg (sub_nonneg.mpr hgp')]
      nlinarith only [hb,mul_nonneg ht.le (sub_nonneg.mpr hqf')]

end Ranks
end
end V8.RealModel

