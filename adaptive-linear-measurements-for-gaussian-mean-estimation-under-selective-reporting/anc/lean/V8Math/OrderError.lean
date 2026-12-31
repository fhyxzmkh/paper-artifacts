import V8Math.OrderLipschitz

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

variable {k : ℕ} {τ K : ℝ} {f : ℝ → ℝ}

theorem LogLip.single_gap (hf : LogLip f K) (h : Cut n k τ) {y : Reports n}
    (hy : ∀ j, 0 < y j) (i : Fin n) :
    excess f τ (order i y)-entry k i*(f (order i y)-f τ) ∈
      Icc 0 (K*((cutHit τ (order i y)-entry k i)*logMove τ (order h.idx y))) := by
  let x := order i y
  let v := order h.idx y
  have hx : 0 < x := hy _
  have hv : 0 < v := hy _
  have ht := h.tp
  change excess f τ x-entry k i*(f x-f τ) ∈ Icc 0 (K*((cutHit τ x-entry k i)*logMove τ v))
  by_cases hi : i.val < k
  · have e : entry k i = 1 := ite_eq_left hi
    have hle : x ≤ v := order_mono y (show i ≤ h.idx by rw [Fin.le_def]; have := h.idx_eq;omega)
    rw [e,one_mul]
    rcases le_or_gt x τ with hl|hl
    · have hh : x ∈ Ioc 0 τ := ⟨hx,hl⟩
      simp [cutHit,hh,hf.low hx hl]
    · have hx' := hl
      have hl' := hl.le
      have hh : x ∉ Ioc 0 τ := fun he => hx'.not_ge he.2
      rw [hf.high ht hl',cutHit,indicator_of_notMem hh,logMove]
      have hb := (hf.diff ht hl').trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_right (log_le_log hx hle) _) hf.nn)
      constructor <;> linarith [hf.anti ht hl']
  have e : entry k i = 0 := ite_eq_right hi
  have hle : v ≤ x := order_mono y (show h.idx ≤ i by rw [Fin.le_def];have := h.idx_eq;omega)
  rw [e,zero_mul,sub_zero,sub_zero]
  rcases le_or_gt x τ with hl|hl
  · have hh : x ∈ Ioc 0 τ := ⟨hx,hl⟩
    rw [cutHit,indicator_of_mem hh,one_mul,hf.low hx hl,logMove]
    exact ⟨sub_nonneg.mpr (hf.anti hx hl),(hf.diff hx hl).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (log_le_log hv hle) _) hf.nn)⟩
  have hh : x ∉ Ioc 0 τ := fun he => hl.not_ge he.2
  simp [cutHit,hh,hf.high ht hl.le]

end Ranks

end
end V8.RealModel
