import V8Math.SlideGrowth

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def slideBase : ℝ := 400*10^6*phi 10*Real.exp 0.30045
def slideEnvelope (x : ℝ) :=
  (Ioi (10:ℝ)).indicator (fun u => (slideBase*Real.exp 93)*Real.exp (-9.3*u)) x

theorem phi_factor (x : ℝ) : phi x = phi 0 * Real.exp (-x^2/2) := by simp [phi_eq]

theorem slideBase_pos : 0 < slideBase := by
  have h := phi_pos 10
  unfold slideBase
  positivity

theorem slideBase_small : slideBase/9.3+slideBase/9.3 < 1/10^12 := by
  have h1 : (2.7:ℝ)^49 ≤ Real.exp 49 := by
    calc
      _ ≤ (Real.exp 1)^49 := pow_le_pow_left₀ (by norm_num)
        (by linarith only [Real.exp_one_gt_d9]) _
      _ = _ := by rw [← Real.exp_natCast_mul];norm_num
  have h0 : phi 0 ≤ 1 := by linarith only [capBiasUnit_density,biasUnit_bounds.2.2.2]
  have he : slideBase = 400*10^6*phi 0 * Real.exp (-10^2/2+0.30045) := by
    rw [slideBase,phi_factor 10,Real.exp_add]
    ring
  have h2 : slideBase ≤ 400*10^6*(Real.exp 49)⁻¹ := by
    rw [he,← Real.exp_neg]
    exact mul_le_mul (mul_le_of_le_one_right (by norm_num) h0)
      (Real.exp_le_exp.mpr (by norm_num)) (Real.exp_pos _).le (by norm_num)
  have h3 : 400*10^6*(Real.exp 49)⁻¹ < 4/10^12 := by
    rw [← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
    linarith only [h1]
  rw [show (9.3:ℝ) = 93/10 by norm_num]
  linarith only [h2,h3]

theorem slideEnvelope_nonneg (x : ℝ) : 0 ≤ slideEnvelope x := by
  have hp := slideBase_pos
  unfold slideEnvelope
  exact indicator_nonneg (fun _ _ => by positivity) _

theorem slideEnvelope_integrable : Integrable slideEnvelope := by
  exact (integrable_indicator_iff measurableSet_Ioi).mpr
    ((integrableOn_exp_mul_Ioi (by norm_num : (-9.3:ℝ) < 0) 10).const_mul _)

theorem slideEnvelope_mass : (∫ x, slideEnvelope x) = slideBase/9.3 := by
  unfold slideEnvelope
  rw [integral_indicator measurableSet_Ioi,integral_const_mul,
    integral_exp_mul_Ioi (by norm_num : (-9.3:ℝ)<0)]
  rw [show (-9.3:ℝ)*10 = -93 by norm_num,Real.exp_neg]
  field_simp

theorem slideEnvelope_large {x : ℝ} (hx : 10 < x) :
    phi x * (Real.exp (0.00045+0.03*x) * (20*x^3)^2) ≤ slideEnvelope x := by
  have hp := phi_pos 0
  have hx0 : 0 < x := by linarith
  have h1 : x ≤ 10*Real.exp ((x-10)/10) := by linarith [Real.add_one_le_exp ((x-10)/10)]
  have h2 : (20*x^3)^2 ≤ 400*10^6*Real.exp (6*((x-10)/10)) := by
    have he : Real.exp (6*((x-10)/10)) = Real.exp ((x-10)/10)^6 := by
      rw [← Real.exp_natCast_mul];norm_num
    rw [he]
    have hh := pow_le_pow_left₀ hx0.le h1 6
    linarith only [hh]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    (phi_pos x).le).trans
  rw [slideEnvelope,indicator_of_mem (show x ∈ Ioi (10:ℝ) from hx),slideBase,
    phi_factor x,phi_factor 10]
  have h3 : -x^2/2+(0.00045+0.03*x)+6*((x-10)/10) ≤
      -10^2/2+0.30045+93+ -9.3*x := by linarith only [sq_nonneg (x-10),hx]
  have ht := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3)
    (by positivity : 0 ≤ 400*10^6*phi 0)
  simp only [Real.exp_add] at ht ⊢
  linarith only [ht]

end
end V8.RealModel
