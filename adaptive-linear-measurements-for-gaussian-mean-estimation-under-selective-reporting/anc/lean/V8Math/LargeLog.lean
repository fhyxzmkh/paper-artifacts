import V8Math.BitLarge

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def logScale (x : ℝ) := √(2*Real.log x)

theorem logScale_tendsto : Tendsto logScale atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))

theorem logScale_sq {x : ℝ} (hx : 1 ≤ x) : (logScale x)^2 = 2*Real.log x :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_nonneg hx))

theorem logScale_size {x : ℝ} (hx : 1 ≤ x) : x = Real.exp (logScale x^2/2) := by
  rw [logScale_sq hx,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.exp_log (zero_lt_one.trans_le hx)]

structure LargeLog (n : ℕ) (L : ℝ) : Prop where
  size : (n:ℝ) = Real.exp (L^2/2)
  big : 1000000 ≤ L
  log_high : 120 ≤ Real.log L
  log_low : Real.log L ≤ L/1000

theorem eventually_largeLog : ∀ᶠ n : ℕ in atTop, LargeLog n (logScale n) := by
  have h := logScale_tendsto.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := Real.tendsto_log_atTop.comp h
  have hk := Real.isLittleO_log_id_atTop.def (show (0:ℝ) < 1/1000 by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℕ),h.eventually (eventually_ge_atTop 1000000),
    hh.eventually (eventually_ge_atTop 120),h.eventually hk] with n hn hb hu hl
  change 1000000 ≤ logScale n at hb
  refine ⟨logScale_size (by exact_mod_cast hn),hb,hu,?_⟩
  change ‖Real.log (logScale n)‖ ≤ 1/1000 * ‖logScale n‖ at hl
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by linarith)] at hl
  linarith [le_abs_self (Real.log (logScale n))]

theorem LargeLog.pos {n : ℕ} {L : ℝ} (h : LargeLog n L) : 0 < L := by linarith [h.big]

theorem LargeLog.npos {n : ℕ} {L : ℝ} (h : LargeLog n L) : 0 < (n:ℝ) := by
  rw [h.size]
  exact Real.exp_pos _

namespace PrivateBit

def a := Real.log 3/2
def B (L : ℝ) := L-2-(2*Real.log L-120)/L
def delta (L : ℝ) := Real.log 3/B L
def zStar (L : ℝ) := L-2-(2*Real.log L-60)/L
def start (L : ℝ) := -1+3/L
def bN (n : ℕ) (L : ℝ) := Real.exp (8*L)/n
def rareCut (n : ℕ) (L : ℝ) := 4*bN n L
def smallLimit (n : ℕ) (L : ℝ) := 0.000001*L/n
def eta (n : ℕ) (L : ℝ) := rareCut n L * Q (L/8)
def hZero (L : ℝ) := a/(L+10*Real.log L/L)
def tail (L : ℝ) := L+6*Real.log L/L
def spacing (L : ℝ) := 3/(L*√L)
def slack (L : ℝ) := 24/√L
def leading (L : ℝ) := a^2/L^2+4*a^2/L^3+4*a^2*Real.log L/L^4

theorem a_range : 0.54 < a ∧ a < 0.55 := by
  unfold a
  constructor <;> linarith [Real.log_three_gt_d9,Real.log_three_lt_d9]

theorem a_radius : a = radius (1/2) := by norm_num [a,radius]

theorem exp_a : Real.exp a = √3 := by
  rw [a,Real.exp_half,Real.exp_log (by norm_num)]

end PrivateBit

end
end V8.RealModel
