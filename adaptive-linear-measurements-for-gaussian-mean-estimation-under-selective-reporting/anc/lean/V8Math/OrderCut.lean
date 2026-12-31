import V8Math.OrderFourth

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

def logMove (τ x : ℝ) := log τ-log x

structure Cut (n k : ℕ) (τ : ℝ) : Prop where
  pos : 0 < k
  le : k ≤ n
  size : (k:ℝ) = n*τ

namespace Cut
variable {k : ℕ} {τ : ℝ} (h : Cut n k τ)

def idx (h : Cut n k τ) : Fin n := ⟨k-1,by have := h.pos;have := h.le;omega⟩

include h

theorem np : 0 < (n:ℝ) := by exact_mod_cast h.pos.trans_le h.le
theorem kp : 0 < (k:ℝ) := by exact_mod_cast h.pos

theorem ratio : τ = k/(n:ℝ) := (eq_div_iff h.np.ne').mpr ((mul_comm τ n).trans h.size.symm)

theorem tp : 0 < τ := h.ratio.symm ▸ div_pos h.kp h.np

theorem upper : τ ≤ 1 := by
  rw [h.ratio,div_le_one h.np]
  exact_mod_cast h.le

theorem idx_eq : h.idx.val+1 = k := Nat.sub_add_cancel h.pos

theorem idx_cast : (h.idx.val:ℝ)+1 = k := by exact_mod_cast h.idx_eq

omit h in
theorem move_eq (g : Cut (n+1) k τ) (y : Reports (n+1)) :
    logMove τ (order g.idx y) = surprise g.idx y-center n g.idx.val := by
  unfold logMove surprise T center
  have he := congrArg log g.ratio
  rw [log_div g.kp.ne' g.np.ne'] at he
  rw [he,g.idx_cast,Nat.cast_add,Nat.cast_one]
  ring

theorem move_stats :
    FourthLp (fun y => logMove τ (order h.idx y)) (uniformSample n) ∧
    (∫ y, logMove τ (order h.idx y)^4 ∂uniformSample n) ≤ 296/(k:ℝ)^2 := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ (h.pos.trans_le h.le))
  | succ n =>
    simp_rw [h.move_eq]
    refine ⟨surprise_distance _ _,(fourth_center_bound _).trans_eq ?_⟩
    rw [step,h.idx_cast]
    ring

end Cut

end Ranks

end
end V8.RealModel
