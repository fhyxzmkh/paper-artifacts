import V8Math.ComplexSignal
import V8Math.CapConstants

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {t : ℝ} {ζ : ℂ} {k : ℕ}

theorem signalC_high_order (ht : 0 < t) (he : t ≤ 0.01) (hk : 3 ≤ k)
    (h : (k:ℝ)*signalNorm t (1/k) ≤ 0.202*t) :
    capD (signalC t 1) k ≤ 0.210*t := by
  have hm := signalC_mean (by rw [abs_of_pos ht]; linarith : |t| ≤ 1) 1
  have hx := signalC_envelope ht he 1
  have hl := signalC_lead h 1
  simp only [norm_one,one_mul] at hx hl
  have hi := powerEstimate_basic (by omega : 2 ≤ k) (signalC_lp _ _) hm
    (by positivity : 0 ≤ 0.605*t) (by linarith) hx
  have hs : 2*(0.605*t)^2/(1-2.72*(0.605*t)) ≤ 0.008*t := by
    rw [div_le_iff₀ (by linarith : 0 < 1-2.72*(0.605*t))]
    nlinarith
  linarith only [hi,hs,hl]

theorem high_order_gap (ht : 0 < t) : 0.210*t ≤ 0.9*√(capPert t) := by
  have h : 0.24*t ≤ √(capPert t) := by
    apply Real.le_sqrt_of_sq_le
    rw [capPert]
    nlinarith [sq_nonneg (t^2)]
  linarith

theorem circle_endpoint_two (ht : 0 < t) (he : t ≤ 0.01) (hz : ‖ζ‖ = 0.35/t)
    (h : (2:ℝ)*signalNorm t (1/2) ≤ 0.246*t) :
    capD (signalC t ζ) 2 ≤ 0.133 := by
  have hm := signalC_mean (by rw [abs_of_pos ht]; linarith : |t| ≤ 1) ζ
  have hx := signalC_envelope ht he ζ
  have hl := signalC_lead (k := 2) (C := 0.246) (by push_cast; exact h) ζ
  rw [hz,div_mul_cancel₀ _ ht.ne'] at hx hl
  push_cast at hl
  have hi := powerEstimate_two (signalC_lp _ _) hm (by norm_num) hx
  linarith only [hi,hl]

theorem circle_endpoint_high (ht : 0 < t) (he : t ≤ 0.01) (hz : ‖ζ‖ = 0.35/t)
    (hk : 3 ≤ k) (h : (k:ℝ)*signalNorm t (1/k) ≤ 0.202*t) :
    capD (signalC t ζ) k ≤ 0.133 := by
  have hm := signalC_mean (by rw [abs_of_pos ht]; linarith : |t| ≤ 1) ζ
  have hx := signalC_envelope ht he ζ
  have hl := signalC_lead h ζ
  rw [hz,div_mul_cancel₀ _ ht.ne'] at hx hl
  have hi := powerEstimate_sharp hk (signalC_lp _ _) hm (by norm_num) (by norm_num) hx
  norm_num at hi hl
  linarith only [hi,hl]

theorem capPhi_of_capD {q a : ℝ} {f : ℝ → ℂ} (h : capD f q ≤ a) :
    capPhi f q ≤ 1 + a^2 := by
  have hx := (Real.sqrt_le_iff.mp h).2
  linarith only [hx]

end
end V8.RealModel
