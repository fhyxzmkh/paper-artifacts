import V8Math.PowerEstimate
import V8Math.CapNoise

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def signalC (t : ℝ) (ζ : ℂ) (x : ℝ) := ζ * (signalExcess t x:ℂ)
def signalNorm (t x : ℝ) :=
  √(∫ y, gaussianAverage (√x) (√(1-x)) (signalExcess t) y ^ 2 ∂standardG)

variable {t : ℝ} {ζ : ℂ}

theorem signalC_lp (t : ℝ) (ζ : ℂ) : MemLp (signalC t ζ) 2 standardG :=
  ((signalExcess_lp t).ofReal (K := ℂ)).const_mul ζ

theorem signalC_mean (ht : |t| ≤ 1) (ζ : ℂ) :
    (∫ x, signalC t ζ x ∂standardG) = 0 := by
  unfold signalC
  rw [integral_const_mul,integral_complex_ofReal,signalExcess_mean ht,
    Complex.ofReal_zero,mul_zero]

theorem signalC_average (t : ℝ) (ζ : ℂ) (a b y : ℝ) :
    smoothC a b (signalC t ζ) y =
      ζ*(gaussianAverage a b (signalExcess t) y:ℂ) := by
  unfold smoothC signalC gaussianAverage
  rw [integral_const_mul,integral_complex_ofReal]

theorem signalC_norm (t : ℝ) (ζ : ℂ) (x : ℝ) :
    avgMagnitude (signalC t ζ) x = ‖ζ‖*signalNorm t x := by
  unfold avgMagnitude signalNorm
  simp only [signalC_average,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [integral_const_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

theorem signalC_envelope (ht : 0 < t) (he : t ≤ 0.01) (ζ : ℂ) :
    PowerEnvelope (signalC t ζ) (0.605*(‖ζ‖*t)) := by
  intro x hx
  rw [signalC_norm]
  exact (mul_le_mul_of_nonneg_left (cap_noise ht he hx) (norm_nonneg ζ)).trans_eq (by ring)

theorem signalC_lead {k : ℕ} {C : ℝ} (h : (k:ℝ)*signalNorm t (1/k) ≤ C*t) (ζ : ℂ) :
    (k:ℝ)*avgMagnitude (signalC t ζ) (1/k) ≤ C*(‖ζ‖*t) := by
  rw [signalC_norm]
  exact (le_of_eq (by ring : (k:ℝ)*(‖ζ‖*signalNorm t (1/k)) =
    ‖ζ‖*((k:ℝ)*signalNorm t (1/k)))).trans
    ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring))

end
end V8.RealModel
