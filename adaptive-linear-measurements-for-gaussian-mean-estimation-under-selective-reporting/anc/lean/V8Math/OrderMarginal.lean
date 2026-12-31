import V8Math.OrderTest

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

open scoped Classical

def density (n j : ℕ) (x : ℝ) := ((n:ℝ)+1)*binWeight n j x

theorem order_single (i : Fin n) (f : ℝ → ℝ) (y : Reports n) :
    chosen {i.val} f y = f (order i y) := by
  simp [chosen,Fin.val_inj]

theorem order_eval (i : Fin (n+1)) {f : ℝ → ℝ} (mf : Measurable f)
    (hf : Integrable f uniformCoin) :
    Integrable (fun y => f (order i y)) (uniformSample (n+1)) ∧
      (∫ y, f (order i y) ∂uniformSample (n+1)) = ∫ x, f x*density n i.val x ∂uniformCoin := by
  have e : chosen {i.val} f = (fun y : Reports (n+1) => f (order i y)) := funext (order_single _ _)
  have h := chosen_stats n {i.val} mf hf
  rw [e] at h
  refine ⟨h.1,h.2.trans ?_⟩
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [coin_interior] with x hx
  rw [chance_eq (Ioo_subset_Icc_self hx),density,mul_left_comm]

theorem density_mass (j : ℕ) (hj : j ≤ n) : (∫ x, density n j x ∂uniformCoin) = 1 := by
  have h := (order_eval (n := n) ⟨j,by omega⟩ measurable_const (integrable_const 1)).2
  simpa using h.symm

theorem density_zero (j : ℕ) (hj : n < j) (x : ℝ) : density n j x = 0 := by
  simp [density,binWeight,Nat.choose_eq_zero_of_lt hj]

theorem density_cont (n j : ℕ) : Continuous (density n j) :=
  continuous_const.mul (density_weight n j)

theorem density_range {x : ℝ} (hx : x ∈ Icc 0 1) (n j : ℕ) :
    density n j x ∈ Icc 0 ((n:ℝ)+1) := by
  have h := weight_bounds hx n j
  exact ⟨mul_nonneg (by positivity) h.1,mul_le_of_le_one_right (by positivity) h.2⟩

end Ranks

end
end V8.RealModel
