import V8Math.PaperBatchLower
import V8Math.TreeAllowance

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 570000

namespace V8.RealModel
noncomputable section
namespace Search

theorem threshold_log_window {x z t K : ℝ} (hx : 4 ≤ x) (ht : 128 ≤ t)
    (hz : x ≤ z) (hz₂ : z^2 ≤ x^2+4*log x)
    (hK : K ≤ x^2/4) (h : |t^2-z^2+6*log t| ≤ K) :
    x/2 ≤ t ∧ t ≤ 2*x ∧ |t^2-z^2+6*log z| ≤ K+6*log 4 := by
  have hx0 : 0 < x := by linarith
  have hz0 : 0 < z := hx0.trans_le hz
  have ht0 : 0 < t := by linarith
  have hlogt0 : 0 ≤ log t := log_nonneg (by linarith)
  have hlogt : log t ≤ t := (log_le_sub_one_of_pos ht0).trans (by linarith)
  have hlogx : log x ≤ x := (log_le_sub_one_of_pos hx0).trans (by linarith)
  have hx₁ : 4*x ≤ x^2 := by nlinarith only [mul_nonneg hx0.le (show 0 ≤ x-4 by linarith)]
  have ht₁ : 6*t ≤ t^2 := by nlinarith only [mul_nonneg ht0.le (show 0 ≤ t-6 by linarith)]
  have hL := (abs_le.mp h).1
  have hU := (abs_le.mp h).2
  have hx₂ : x^2 ≤ z^2 := pow_le_pow_left₀ hx0.le hz 2
  have htz : t^2 ≤ 4*x^2 := by linarith only [hlogt0,hU,hz₂,hlogx,hx₁,hK,sq_nonneg x]
  have hzt : x^2/4 ≤ t^2 := by linarith only [hL,hx₂,hlogt,ht₁,hK,sq_nonneg x]
  have hu : t ≤ 2*x := (sq_le_sq₀ ht0.le (by positivity)).mp (by nlinarith only [htz])
  have hl : x/2 ≤ t := (sq_le_sq₀ (by positivity) ht0.le).mp (by nlinarith only [hzt])
  have hz' : z ≤ 2*x := (sq_le_sq₀ hz0.le (by positivity)).mp (by nlinarith only [hz₂,hlogx,hx₁,sq_nonneg x])
  have hRatU : z/t ≤ 4 := (div_le_iff₀ ht0).mpr (by linarith only [hl,hz'])
  have hRatL : t/z ≤ 4 := (div_le_iff₀ hz0).mpr (by linarith only [hz,hu,hx0])
  have hLogU := log_le_log (div_pos hz0 ht0) hRatU
  have hLogL := log_le_log (div_pos ht0 hz0) hRatL
  rw [log_div hz0.ne' ht0.ne'] at hLogU
  rw [log_div ht0.ne' hz0.ne'] at hLogL
  have hLog : |6*(log z-log t)| ≤ 6*log 4 := abs_le.mpr ⟨by linarith only [hLogL],by linarith only [hLogU]⟩
  refine ⟨hl,hu,?_⟩
  calc
    _ = |(t^2-z^2+6*log t)+6*(log z-log t)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h hLog)

theorem threshold_risk_window {ε x z t K : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/2))
    (hx : 1 ≤ x) (hz : x ≤ z) (hz' : z ≤ 2*x) (ht : x/2 ≤ t)
    (hK : 0 ≤ K) (h : |t^2-z^2+6*log z| ≤ K) :
    radius ε^2*(1/t^2-2/t^4+1/t^4) ≤
      riskSeries ε z + (4*((24+2*K)^2+K))*ε^2/x^4 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hz0 : 0 < z := hx0.trans_le hz
  have ht0 : 0 < t := (by positivity : 0 < x/2).trans_le ht
  have htz : z ≤ 4*t := by linarith only [hz',ht]
  have ht1 : 1/2 ≤ t := by linarith only [hx,ht]
  have hlogz0 : 0 ≤ log z := log_nonneg (hx.trans hz)
  have hlogz : log z ≤ z := (log_le_sub_one_of_pos hz0).trans (by linarith)
  let d := z^2-t^2
  have hdd : |d| ≤ (24+2*K)*t := by
    have h1 : |d-6*log z| ≤ K := by
      rw [show d-6*log z = -(t^2-z^2+6*log z) by unfold d; ring,abs_neg]
      exact h
    calc
      |d| = |(d-6*log z)+6*log z| := by ring_nf
      _ ≤ K+6*log z := (abs_add_le _ _).trans (add_le_add h1
          (by rw [abs_of_nonneg (by positivity)]))
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left ht1 hK
        nlinarith only [hh,hlogz,htz]
  have hD : d^2/t^2 ≤ (24+2*K)^2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hdd 2
    rw [sq_abs,mul_pow] at h1
    exact (div_le_iff₀ (sq_pos_of_pos ht0)).mpr h1
  have hId : 1/t^2-(1/z^2+6*log z/z^4) = ((d-6*log z)+d^2/t^2)/z^4 := by
    dsimp only [d]
    field_simp
    ring
  have hSmall : (d-6*log z)+d^2/t^2 ≤ (24+2*K)^2+K := by
    have h' := (abs_le.mp h).1
    dsimp only [d]
    linarith only [h',hD]
  have hNon : 0 ≤ (24+2*K)^2+K := by positivity
  have hRad : radius ε^2 ≤ 4*ε^2 := by
    have hb : radius ε ≤ 2*ε := (radius_compare he).2
    have h' := pow_le_pow_left₀ (radius_bounds he.1 he.2).1.le hb 2
    nlinarith only [h']
  have hBound : (radius ε)^2*(1/t^2-(1/z^2+6*log z/z^4)) ≤
        4*((24+2*K)^2+K)*ε^2/x^4 := by
    rw [hId]
    calc
      _ ≤ (radius ε)^2*(((24+2*K)^2+K)/z^4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hSmall (by positivity)) (sq_nonneg _)
      _ ≤ 4*ε^2*(((24+2*K)^2+K)/x^4) := mul_le_mul hRad
        (div_le_div_of_nonneg_left hNon (by positivity) (pow_le_pow_left₀ hx0.le hz 4)) (by positivity) (by positivity)
      _ = _ := by ring
  unfold riskSeries
  have hNeg : 0 ≤ radius ε^2/t^4 := by positivity
  calc
    _ = radius ε^2*(1/z^2+6*log z/z^4) +
        (radius ε^2*(1/t^2-(1/z^2+6*log z/z^4)) - radius ε^2/t^4) := by ring
    _ ≤ _ := add_le_add le_rfl ((sub_le_self _ hNeg).trans hBound)

end Search
end
end V8.RealModel
