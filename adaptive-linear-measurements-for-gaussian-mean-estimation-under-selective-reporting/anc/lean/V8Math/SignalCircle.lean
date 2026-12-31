import V8Math.HalfEnergy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {t q : ℝ} {ζ : ℂ}

theorem capD_signal_high (ht : 0 < t) (he : t ≤ 0.01) {k : ℕ} (hk : 3 ≤ k) :
    capD (signalC t 1) k ≤ 0.210*t :=
  signalC_high_order ht he hk (signal_first_high ht he (by exact_mod_cast hk))

theorem capD_signal_gap (ht : 0 < t) (he : t ≤ 0.01) {k : ℕ} (hk : 3 ≤ k) :
    capD (signalC t 1) k ≤ 0.9*√(capPert t) :=
  (capD_signal_high ht he hk).trans (high_order_gap ht)

theorem capD_circle_integer (ht : 0 < t) (he : t ≤ 0.01) (hz : ‖ζ‖ = 0.35/t)
    (k : ℕ) (hk : 2 ≤ k) : capD (signalC t ζ) k ≤ 0.133 := by
  rcases hk.eq_or_lt with h|h
  · subst k
    push_cast
    exact circle_endpoint_two ht he hz (signal_first_pair ht he)
  · exact circle_endpoint_high ht he hz h (signal_first_high ht he
      (by exact_mod_cast (show 3 ≤ k from h)))

theorem capD_circle (ht : 0 < t) (he : t ≤ 0.01) (hz : ‖ζ‖ = 0.35/t)
    (hq : 2 ≤ q) : capD (signalC t ζ) q < 0.138 := by
  have h := capD_uniform hq (signalC_lp t ζ) (signalC_mean
    (by rw [abs_of_pos ht];linarith) ζ) (capD_circle_integer ht he hz)
  have h1 := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num)
  linarith only [h,h1]

theorem capPhi_circle (ht : 0 < t) (he : t ≤ 0.01) (hz : ‖ζ‖ = 0.35/t)
    (hq : 2 ≤ q) : capPhi (signalC t ζ) q ≤ 1+0.138^2 :=
  capPhi_of_capD (capD_circle ht he hz hq).le

end
end V8.RealModel
