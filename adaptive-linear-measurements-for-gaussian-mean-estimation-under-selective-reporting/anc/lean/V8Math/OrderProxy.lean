import V8Math.OrderError

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

variable {k : ℕ} {τ K : ℝ} {f : ℝ → ℝ}

theorem order_sum (f : ℝ → ℝ) (y : Reports n) :
    (∑ i, f (order i y)) = sampleSum f y :=
  Equiv.sum_comp (Tuple.sort y) (fun j => f (y j))

theorem order_total_error (h : Cut n k τ) (f : ℝ → ℝ) (y : Reports n) :
    (∑ i, (excess f τ (order i y)-entry k i*(f (order i y)-f τ))) =
      sampleSum (excess f τ) y-(total k f y-k*f τ) := by
  simp_rw [mul_sub,Finset.sum_sub_distrib,order_sum,← Finset.sum_mul,h.entries]
  rfl

theorem Cut.error_sum (h : Cut n k τ) (y : Reports n) :
    (∑ i, K*((cutHit τ (order i y)-entry k i)*logMove τ (order h.idx y))) =
      K*h.proxyError y := by
  rw [← Finset.mul_sum,← Finset.sum_mul,Finset.sum_sub_distrib,order_sum,h.entries,
    Cut.proxyError,countError,h.size]

theorem LogLip.gap (hf : LogLip f K) (h : Cut n k τ) {y : Reports n}
    (hy : ∀ j, 0 < y j) :
    approx k f τ y-average k f y ∈ Icc 0 (K/k*h.proxyError y) := by
  have hh := hf.single_gap h hy
  have h₁ := Finset.sum_nonneg (s := Finset.univ) fun i _ => (hh i).1
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hh i).2
  rw [order_total_error h] at h₁ h₂
  rw [h.error_sum] at h₂
  have hp := h.kp
  rw [approx,average,mem_Icc]
  constructor <;> field_simp <;> linarith

theorem LogLip.gap_sq (hf : LogLip f K) (h : Cut n k τ) {y : Reports n}
    (hy : ∀ j, 0 < y j) :
    (approx k f τ y-average k f y)^2 ≤ (K/k)^2*h.proxyError y^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (hf.gap h hy).1 (hf.gap h hy).2 _

end Ranks

end
end V8.RealModel
