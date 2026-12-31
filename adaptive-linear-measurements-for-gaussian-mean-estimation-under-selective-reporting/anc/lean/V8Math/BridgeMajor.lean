import V8Math.BridgeInformation

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

def major (x : ℝ) :=
  b.dMax^2*b.tent x+2*b.dMax*b.kMax*(|x| * b.tent x)+b.kMax^2*(x^2*b.tent x^2)

def corrInfo := b.dMax^2*b.B 0+2*b.dMax*b.kMax*b.B 1+b.kMax^2*b.C
def info (l : ℝ) := b.evenD 2 1+b.corrInfo/l

theorem kMax_nonneg : 0 ≤ b.kMax :=
  div_nonneg (mul_nonneg b.hp.le (add_nonneg (b.evenD_ge _ _) (b.oddD_ge _ zero_le_one)))
    (b.B_pos _).le

theorem major_bound (x : ℝ) :
    ((b.dMax + b.kMax* |x|)*b.tent x)^2 ≤ b.major x := by
  have h : b.tent x^2 ≤ b.tent x := by
    rw [sq]
    exact mul_le_of_le_one_right (b.tent_ge _) (b.tent_le _)
  have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg b.dMax)
  have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*b.dMax*b.kMax* |x| from
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) b.dMax_nonneg) b.kMax_nonneg) (abs_nonneg _))
  unfold major
  linear_combination h1+h2+(b.kMax^2*b.tent x^2)*(sq_abs x)

theorem major_pos (x : ℝ) : 0 ≤ b.major x := (sq_nonneg _).trans (b.major_bound x)

theorem major_stats : Integrable b.major standardG ∧
    b.c * (∫ x, b.major x ∂standardG) = b.corrInfo := by
  have i1 : Integrable b.tent standardG := b.tent_moments.int
  have i2 : Integrable (fun x => |x| * b.tent x) standardG := by simpa using b.tent_int 1
  have i3 : Integrable (fun x => x^2*b.tent x^2) standardG := by
    simpa only [sq_abs] using b.tent_integrable 2 2
  have i12 : Integrable (fun x => b.dMax^2*b.tent x + 2*b.dMax*b.kMax*(|x| * b.tent x))
      standardG := (i1.const_mul _).add (i2.const_mul _)
  refine ⟨i12.add (i3.const_mul _),?_⟩
  unfold major
  rw [integral_add i12 (i3.const_mul _),integral_add (i1.const_mul _) (i2.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,corrInfo]
  simp only [B,C,pow_zero,pow_one,one_mul]
  ring

theorem major_mass : (∫ x, b.major x*phi x) = ∫ x, b.major x ∂standardG := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  simp_rw [smul_eq_mul,mul_comm (gaussianPDFReal _ _ _)]
  rfl

end TailBridge

end
end V8.RealModel
