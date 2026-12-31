import V8Math.BridgePair
import V8Math.BridgeTent

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

def d (a : ℝ) := (1-b.c*(1-2*Q b.t)-b.evenD 0 a)/b.B 0
def k (a : ℝ) := a*b.h*b.evenD 0 a/b.B 2
def dp (a : ℝ) := -(b.oddD 1 a)/b.B 0
def kp (a : ℝ) := b.h*(b.evenD 0 a+a*b.oddD 1 a)/b.B 2
def dMax := b.oddD 1 1 / b.B 0
def kMin := 2*b.h*b.D 0 0 / b.B 2
def kMax := b.h*(b.evenD 0 1+b.oddD 1 1)/b.B 2

theorem d_deriv (a : ℝ) : HasDerivAt b.d (b.dp a) a := by
  exact ((b.evenD_deriv 0 a).const_sub _).div_const _

theorem k_deriv (a : ℝ) : HasDerivAt b.k (b.kp a) a := by
  convert ((((hasDerivAt_id' a).mul_const b.h).mul (b.evenD_deriv 0 a)).div_const (b.B 2)) using 1
  · rfl
  simp only [kp]
  ring

theorem d_neg (a : ℝ) : b.d (-a) = b.d a := by simp [d,evenD,add_comm]

theorem k_neg (a : ℝ) : b.k (-a) = -b.k a := by
  simp [k,evenD,add_comm,neg_div]

theorem dp_neg (a : ℝ) : b.dp (-a) = -b.dp a := by
  simp only [dp,oddD,neg_neg]
  ring

theorem kp_neg (a : ℝ) : b.kp (-a) = b.kp a := by
  simp only [kp,evenD,oddD,neg_neg]
  ring

theorem k_nonneg : 0 ≤ b.k 1 :=
  div_nonneg (mul_nonneg (mul_nonneg zero_le_one b.hp.le) (b.evenD_ge _ _)) (b.B_pos _).le

theorem dMax_nonneg : 0 ≤ b.dMax := div_nonneg (b.oddD_ge _ zero_le_one) (b.B_pos _).le

theorem kMin_nonneg : 0 ≤ b.kMin :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) b.hp.le) (b.D_nonneg _ _)) (b.B_pos _).le

theorem d_bounds {a : ℝ} (ha : |a| ≤ 1) : b.d 1 ≤ b.d a ∧ b.d a ≤ b.d 1+b.dMax := by
  constructor
  · exact div_le_div_of_nonneg_right (sub_le_sub_left (b.evenD_high 0 ha) _) (b.B_pos _).le
  unfold d dMax
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (b.B_pos _).le
  linarith only [b.evenD_gap 0,b.evenD_low 0 a]

theorem dp_bound {a : ℝ} (ha : |a| ≤ 1) : |b.dp a| ≤ b.dMax := by
  rw [dp,abs_div,abs_neg,abs_of_pos (b.B_pos 0),b.oddD_abs]
  exact div_le_div_of_nonneg_right (b.oddD_mono _ ha) (b.B_pos _).le

theorem k_bound {a : ℝ} (ha : |a| ≤ 1) : |b.k a| ≤ b.k 1 := by
  rw [k,k,abs_div,abs_mul,abs_mul,abs_of_pos b.hp,abs_of_nonneg (b.evenD_ge _ _),
    abs_of_pos (b.B_pos 2)]
  exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right ha b.hp.le)
    (b.evenD_high 0 ha) (b.evenD_ge _ _) (by simpa using b.hp.le)) (b.B_pos 2).le

end TailBridge

end
end V8.RealModel
