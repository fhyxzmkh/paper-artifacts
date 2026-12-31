import V8Math.MillBench

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N M p k : ℕ} {d : ℝ}

theorem mill_reference_drop {x y a b c : ℝ} (hx : 0 < x) (h : x ≤ y)
    (ha : x ≤ a) (hb : y ≤ b) (he : b-a = y-x) (hc : c ≤ 1) :
    c/a-c/b ≤ 1/x-1/y := by
  have hy := hx.trans_le h
  have hA := hx.trans_le ha
  have hB := hy.trans_le hb
  rw [div_sub_div _ _ hA.ne' hB.ne',div_sub_div _ _ hx.ne' hy.ne',
    one_mul,mul_one,mul_comm a c,← mul_sub,he]
  exact div_le_div₀ (sub_nonneg.mpr h) (mul_le_of_le_one_left (sub_nonneg.mpr h) hc)
    (by positivity) (mul_le_mul ha hb hy.le hA.le)

theorem millS_anti (hk : k ≤ 100) (hM : 1000000 ≤ M) (hm : M ≤ N) :
    millS N k ≤ millS M k := by
  have hx : 0 < M-3*k := by omega
  have hy : ((M-3*k:ℕ):ℝ) ≤ ((N-3*k:ℕ):ℝ) := by exact_mod_cast Nat.sub_le_sub_right hm (3*k)
  have hu := millUnit_pos
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hy (sq_nonneg _))

theorem millS_gap (hk : k ≤ 100) (h : MillRange M p d) (hm : M ≤ N) :
    (1-millUnit^2-millB d)/(millUnit^2*(M+100))-
      (1-millUnit^2-millB d)/(millUnit^2*(N+100)) ≤ millS M k-millS N k := by
  have hu := millUnit_pos
  have hM := h.reports
  have hx : 0 < M-3*k := by omega
  have hy : 0 < N-3*k := by omega
  have h₁ : ((M-3*k:ℕ):ℝ) ≤ ((N-3*k:ℕ):ℝ) := by exact_mod_cast Nat.sub_le_sub_right hm (3*k)
  have h₂ : ((M-3*k:ℕ):ℝ) ≤ M+100 := by exact_mod_cast (show M-3*k ≤ M+100 by omega)
  have h₃ : ((N-3*k:ℕ):ℝ) ≤ N+100 := by exact_mod_cast (show N-3*k ≤ N+100 by omega)
  apply mill_reference_drop (by positivity) (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
  · rw [mul_comm (millUnit^2)];exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  · rw [mul_comm (millUnit^2)];exact mul_le_mul_of_nonneg_right h₃ (by positivity)
  · rw [Nat.cast_sub (by omega : 3*k ≤ N),Nat.cast_sub (by omega : 3*k ≤ M)]
    ring
  · linarith only [h.B_range.1,sq_nonneg millUnit]

end
end V8.RealModel
