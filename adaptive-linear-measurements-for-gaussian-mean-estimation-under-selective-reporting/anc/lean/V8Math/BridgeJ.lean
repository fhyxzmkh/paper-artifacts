import V8Math.BridgeSplit

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

def J0 (x : ℝ) := ∫ y in Ioi x, b.tent y ∂standardG
def J1 (x : ℝ) := ∫ y in Ioi x, y*b.tent y ∂standardG

theorem J0_bounds (x : ℝ) : 0 ≤ b.J0 x ∧ b.J0 x ≤ 1 := by
  refine ⟨integral_nonneg b.tent_ge,?_⟩
  apply (setIntegral_le_integral b.tent_moments.int (ae_of_all _ b.tent_ge)).trans
  simpa using integral_mono b.tent_moments.int (integrable_const 1) b.tent_le

theorem J1_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ b.J1 x ∧ b.J1 x ≤ phi x := by
  have hp {y : ℝ} (hy : y ∈ Ioi x) := hx.trans (mem_Ioi.mp hy).le
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun y hy => mul_nonneg (hp hy) (b.tent_ge y),?_⟩
  rw [← standard_upper_first]
  exact setIntegral_mono_on b.tent_x_int.integrableOn
    (standardG_memLp.integrable (by norm_num)).integrableOn measurableSet_Ioi
    fun y hy => mul_le_of_le_one_right (hp hy) (b.tent_le y)

theorem slice_partial (j : ℕ) (a : ℝ) {x : ℝ} (hx : x ≤ b.t) :
    b.c * (∫ y in Ioi x, b.slice j a y ∂standardG) = b.D j a := by
  rw [← b.slice_moment j a,← integral_indicator measurableSet_Ioi]
  congr 2
  funext y
  by_cases hy : x < y
  · simp [hy]
  have he : ¬ b.t < y := not_lt.mpr ((not_lt.mp hy).trans hx)
  simp [hy,slice,he]

theorem flux_center (a : ℝ) {x : ℝ} (hx : x ∈ Icc 0 b.t) :
    b.flux a x = b.D 1 a + b.c*(b.dp a*b.J0 x-b.kp a*b.J1 x) := by
  have hn (y : ℝ) (hy : y ∈ Ioi x) :
      b.change a y = b.slice 1 a y + (b.dp a*b.tent y-b.kp a*(y*b.tent y)) := by
    have hs : b.slice 1 (-a) (-y) = 0 := by
      have e : ¬ b.t < -y := by linarith [hx.1,mem_Ioi.mp hy,b.tp]
      simp [slice,e]
    rw [change,hs,adjust]
    ring
  have he := setIntegral_congr_fun (μ := standardG) measurableSet_Ioi
    (show EqOn (b.change a) (fun y => b.slice 1 a y + (b.dp a*b.tent y-b.kp a*(y*b.tent y)))
      (Ioi x) from hn)
  have h1 := b.tent_moments.int.const_mul (b.dp a)
  have h2 := b.tent_x_int.const_mul (b.kp a)
  have hh : Integrable (fun y => b.dp a*b.tent y-b.kp a*(y*b.tent y)) standardG := h1.sub h2
  unfold flux flow
  rw [std_upper,integral_const_mul,he,integral_add (b.slice_int _ _).integrableOn hh.integrableOn,
    integral_sub h1.integrableOn h2.integrableOn,integral_const_mul,integral_const_mul,
    mul_add,b.slice_partial _ _ hx.2]
  rfl

end TailBridge

end
end V8.RealModel
