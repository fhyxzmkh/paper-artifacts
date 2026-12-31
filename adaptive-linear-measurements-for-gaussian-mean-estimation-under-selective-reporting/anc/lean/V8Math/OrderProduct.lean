import V8Math.OrderCut
import V8Math.OrderCountCost
import V8Math.PilotGood

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

namespace Cut
variable {k : ℕ} {τ : ℝ} (h : Cut n k τ)

def proxyError (h : Cut n k τ) (y : Reports n) :=
  countError n τ y * logMove τ (order h.idx y)

include h

theorem proxy_int : Integrable (fun y => h.proxyError y^2) (uniformSample n) := by
  simp_rw [proxyError,mul_pow]
  exact (countError_lp n ⟨h.tp.le,h.upper⟩).square.integrable_mul h.move_stats.1.square

theorem proxy_second : (∫ y, h.proxyError y^2 ∂uniformSample n) ≤ 36 := by
  have ha := countError_lp n ⟨h.tp.le,h.upper⟩
  have he := integral_cauchy ha.square h.move_stats.1.square
  simp only [← pow_mul,show 2*2 = (4:ℕ) by decide] at he
  simp_rw [proxyError,mul_pow]
  apply ((le_abs_self _).trans he).trans
  have hc := countError_cut ⟨h.tp.le,h.upper⟩ h.size h.pos
  apply (mul_le_mul (sqrt_le_sqrt hc) (sqrt_le_sqrt h.move_stats.2)
    (sqrt_nonneg _) (sqrt_nonneg _)).trans
  rw [← sqrt_mul (by positivity)]
  apply sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  have hk := h.kp
  field_simp
  norm_num

end Cut

end Ranks

end
end V8.RealModel
