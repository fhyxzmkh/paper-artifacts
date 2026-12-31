import V8Math.OrderSharpVariance
import V8Math.OrderRiskArithmetic
import V8Math.SubsetCount
import V8Math.BatchFixed
import V8Math.FixedBridge

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 120000

namespace V8.RealModel
noncomputable section
namespace Ranks

private theorem midpoint_mean_abs_le {n k : ℕ} {τ K : ℝ} {f g U L : ℝ → ℝ}
    (h : Cut n k τ) (hf : LogLip f K) (hg : LogLip g K) (hU : LogLip U K) (hL : LogLip L K)
    (hband : ∀ x, 0 < x → f x ∈ Icc (L x) (U x) ∧ g x ∈ Icc (L x) (U x)) :
    |∫ y, tailMidpoint k f g y ∂uniformSample n| ≤ (rankMean n k U-rankMean n k L)/2 := by
  have hfl := rankMean_mono h hL hf (fun _ hx => (hband _ hx).1.1)
  have hfu := rankMean_mono h hf hU (fun _ hx => (hband _ hx).1.2)
  have hgl := rankMean_mono h hL hg (fun _ hx => (hband _ hx).2.1)
  have hgu := rankMean_mono h hg hU (fun _ hx => (hband _ hx).2.2)
  rw [tailMidpoint_mean h hf hg]
  exact abs_le.mpr ⟨by linarith only [hfl,hgu],by linarith only [hfu,hgl]⟩

private theorem Zone.midpoint_bias_width {n : ℕ} {ε t : ℝ} (z : Zone n ε t) :
    envelopeBias n ε t ≤ centralWidth (radius ε) t + 1610*radius ε/t^5 := by
  have h := (abs_le.mp (z.width_average z.gaussian_endpoints z.upperEnvelope_logLip
    z.lowerEnvelope_logLip)).2
  change envelopeBias n ε t-centralWidth (radius ε) t ≤ 1610*radius ε/t^5 at h
  exact (sub_le_iff_le_add.mp h).trans_eq (add_comm _ _)

private theorem square_integral_variance {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    (∫ y, X y^2 ∂μ) = (∫ y, X y ∂μ)^2+variance X μ := by
  have h := variance_eq_sub hX
  change variance X μ = (∫ y, X y^2 ∂μ)-(∫ y, X y ∂μ)^2 at h
  linarith only [h]

private theorem Zone.clipped_risk_decomposition {n : ℕ} {ε t μ : ℝ} {P : Measure ℝ}
    (z : Zone n ε t) (hp : InBand μ ε P) (hμ : μ ∈ Icc (-1:ℝ) 1) :
    let τ := cutoff t ε n
    let k := ranks t ε
    let f := rightQuantile (centeredLaw P μ) τ
    let g := leftQuantile (centeredLaw P μ) τ
    (∫ y, (clipLocation (rawTailMidpoint k y)-μ)^2 ∂copies P n) ≤
      (∫ y, tailMidpoint k f g y ∂uniformSample n)^2 +
      variance (tailMidpoint k f g) (uniformSample n) + 8*exp (-(k:ℝ)/4) := by
  intro τ k f g
  have hf : LogLip f (6/t) := z.rightQuantile_logLip (centeredLaw_band hp)
  have hg : LogLip g (6/t) := z.leftQuantile_logLip (centeredLaw_band hp)
  have hr := z.clippedTailMidpoint_risk hp hμ hf hg
  change (∫ y, (clipLocation (rawTailMidpoint k y)-μ)^2 ∂copies P n) ≤
    (∫ y, tailMidpoint k f g y^2 ∂uniformSample n)+8*exp (-(k:ℝ)/4) at hr
  rw [square_integral_variance (tailMidpoint_lp z.cut hf hg)] at hr
  exact hr

theorem tail_midpoint_components_upper_uniform {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ T : ℝ, ∀ {n : ℕ} {ε t μ : ℝ} {P : Measure ℝ}
      (_z : Zone n ε t), T ≤ t → InBand μ ε P →
        let X := coupledTailMidpoint (centeredLaw P μ) (ranks t ε) (cutoff t ε n)
        MemLp X 2 (uniformSample n) ∧
        |∫ y, X y ∂uniformSample n| ≤ radius ε/t ∧
        variance X (uniformSample n) ≤ 49/((ranks t ε:ℝ)*t^2) ∧
        (∫ y, X y^2 ∂uniformSample n) + 8*exp (-(ranks t ε:ℝ)/4) ≤
          radius ε^2*(1/t^2-2/t^4+ξ/t^4) := by
  obtain ⟨η,hη,T,hsharp⟩ := near_bias_variance (show 0 < ξ/4 by positivity)
  let T₁ := max T (max (101/η) (18736/ξ))
  refine ⟨T₁,?_⟩
  intro n ε t μ P z ht hp
  let τ := cutoff t ε n
  let k := ranks t ε
  let A := radius ε
  let f := rightQuantile (centeredLaw P μ) τ
  let g := leftQuantile (centeredLaw P μ) τ
  let upper := gaussianEnvelope (1+ε) τ
  let lower := gaussianEnvelope (1-ε) τ
  let B := envelopeBias n ε t
  let b := ∫ y, tailMidpoint k f g y ∂uniformSample n
  let V := variance (tailMidpoint k f g) (uniformSample n)
  have hT : T ≤ t := (le_max_left _ _).trans ht
  have ht0 := z.tp
  have hts : t ≤ t^2 := by nlinarith only [mul_nonneg ht0.le (show 0 ≤ t-1 by linarith [z.big])]
  have hfar : (2:ℝ)*49+3 ≤ η*t^2 := by
    have ht' : 101/η ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
    have h := (div_le_iff₀ hη).mp (ht'.trans hts)
    linarith only [h]
  have hnear : 18736 ≤ ξ*t^2 := by
    have ht' : 18736/ξ ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
    simpa only [mul_comm] using (div_le_iff₀ hξ).mp (ht'.trans hts)
  have hf : LogLip f (6/t) := z.rightQuantile_logLip (centeredLaw_band hp)
  have hg : LogLip g (6/t) := z.leftQuantile_logLip (centeredLaw_band hp)
  have hu : LogLip upper (6/t) := z.upperEnvelope_logLip
  have hl : LogLip lower (6/t) := z.lowerEnvelope_logLip
  have hb : |b| ≤ B := midpoint_mean_abs_le z.cut hf hg hu hl
    (fun _ hx => z.centered_quantile_envelopes hp hx)
  have hw : B ≤ centralWidth A t + 1610*A/t^5 := z.midpoint_bias_width
  have hv : V ≤ 49/((k:ℝ)*t^2) := z.midpoint_variance_crude hf hg
  have hsharp' : t*(B-|b|) ≤ η → V ≤ (1+ξ/4)/((k:ℝ)*t^2) := hsharp z hT hp
  have hLp := tailMidpoint_lp z.cut hf hg
  refine ⟨hLp,hb.trans (z.width_le_main hw),hv,?_⟩
  change (∫ y, tailMidpoint k f g y^2 ∂uniformSample n) + 8*exp (-(k:ℝ)/4) ≤ _
  rw [square_integral_variance hLp]
  exact z.sharp_risk_arithmetic (B:=B) (b:=b) (V:=V) (C:=49) (η:=η) (ξ:=ξ)
    (by norm_num) hη hξ hb hw hv hsharp' le_rfl hfar hnear

theorem tail_read_upper_uniform {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ T : ℝ, ∀ {n : ℕ} {ε t μ : ℝ} {P : Measure ℝ}
      (_z : Zone n ε t), T ≤ t → μ ∈ Icc (-1:ℝ) 1 → InBand μ ε P →
        (∫ y, (clipLocation (rawTailMidpoint (ranks t ε) y)-μ)^2 ∂copies P n) ≤
          radius ε^2*(1/t^2-2/t^4+ξ/t^4) := by
  obtain ⟨T,h⟩ := tail_midpoint_components_upper_uniform hξ
  refine ⟨T,?_⟩
  intro n ε t μ P z ht hμ hp
  have hO := h z ht hp
  have hR := z.clipped_risk_decomposition hp hμ
  have hB := hO.2.2.2
  rw [square_integral_variance hO.1] at hB
  exact hR.trans hB

end Ranks

theorem uniform_subset_fixed_upper {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ bound : ℝ in atTop, ∀ (N m r : ℕ) (ε t : ℝ),
      ε ∈ Ioc (0:ℝ) (1/2) → FixedSite m ε t → m ≤ N → 0 < r → bound ≤ m*ε^2 →
      subsetMinimax N m r ε ≤ radius ε^2*(1/t^2-2/t^4+ξ/t^4) := by
  obtain ⟨T,h⟩ := Ranks.tail_read_upper_uniform hξ
  let T₀ := max (128:ℝ) T
  have h128 : 128 ≤ T₀ := le_max_left _ _
  filter_upwards [eventually_ge_atTop (4*tailIndex T₀)] with bound hbound
  intro N m r ε t he hs hm hr hb
  have ht : T₀ ≤ t := by
    by_contra! hlt
    have hh := tailIndex_mono (mem_Ici.mpr hs.1.le)
      (mem_Ici.mpr (by linarith : 0 ≤ T₀)) hlt
    linarith only [hh,hbound,hb,hs.lower_index he]
  let z : Ranks.Zone m ε t := ⟨he,hs,h128.trans ht⟩
  apply read_subset_le he.1.le hr hm (Ranks.rawTailMidpoint_meas m (ranks t ε))
  intro μ hμ P hp
  exact h z ((le_max_right _ _).trans ht) hμ hp

theorem uniform_fixed_sharp_expansion {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ bound : ℝ in atTop, ∀ (N m : ℕ) (ε t : ℝ),
      ε ∈ Ioc (0:ℝ) (1/2) → FixedSite m ε t → m ≤ N → bound ≤ m*ε^2 →
      |fixedMinimax N m ε-radius ε^2*(1/t^2-2/t^4)| ≤ ξ*(radius ε^2/t^4) := by
  filter_upwards [uniform_subset_fixed_upper hξ,uniform_fixed_lower hξ] with bound hu hl
  intro N m ε t he hs hm hb
  have hup := (batch_le_subset N m 1 ε).trans
    (hu N m 1 ε t he hs hm (by norm_num) hb)
  rw [batch_fixed] at hup
  have hlo := hl N m ε t he hs hb
  rw [show radius ε^2*(1/t^2-(2+ξ)/t^4) =
      radius ε^2*(1/t^2-2/t^4)-ξ*(radius ε^2/t^4) by ring] at hlo
  rw [show radius ε^2*(1/t^2-2/t^4+ξ/t^4) =
      radius ε^2*(1/t^2-2/t^4)+ξ*(radius ε^2/t^4) by ring] at hup
  exact abs_le.mpr ⟨by linarith only [hlo],by linarith only [hup]⟩

theorem uniform_fixed_threshold_expansion {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ bound : ℝ in atTop, ∀ (N m : ℕ) (ε : ℝ),
      ε ∈ Ioc (0:ℝ) (1/2) → 0 < m → m ≤ N → bound ≤ m*ε^2 →
      let t := fixedThreshold m ε
      |fixedMinimax N m ε-radius ε^2*(1/t^2-2/t^4)| ≤ ξ*(radius ε^2/t^4) := by
  filter_upwards [uniform_fixed_sharp_expansion hξ] with bound h
  intro N m ε he hp hm hb t
  exact h N m ε t he (fixedThreshold_spec he hp) hm hb

end
end V8.RealModel

