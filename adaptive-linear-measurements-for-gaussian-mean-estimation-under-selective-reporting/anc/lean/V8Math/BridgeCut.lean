import V8Math.BridgeFlux
import V8Math.Mills

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

def front (x : ℝ) (hx : b.t ≤ x) : TailBridge :=
  ⟨x,b.h,b.c,b.tp.trans_le hx,b.hp,b.cp⟩

def rightMass (a x : ℝ) := ∫ y in Ioi x, b.pdf a y

theorem std_upper (g : ℝ → ℝ) (x : ℝ) :
    (∫ y in Ioi x, g y*phi y) = ∫ y in Ioi x, g y ∂standardG := by
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
    integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    by_cases h : y ∈ Ioi x <;> simp [h,phi,smul_eq_mul,mul_comm]

theorem std_moment (a : ℝ) (j : ℕ) :
    b.D j a = ∫ y in Ioi b.t, b.c*(b.factor j a y*phi y) := by
  rw [integral_const_mul,std_upper]
  rfl

theorem weight_cut (a : ℝ) {x : ℝ} (hx : b.t ≤ x) {y : ℝ} (hy : x < y) :
    b.weight a y = b.weight a x*(b.front x hx).factor 0 a y := by
  rw [b.weight_right a (hx.trans hy.le),b.weight_right a hx]
  simp only [factor,pow_zero,one_mul,excess,front,← exp_add]
  congr 1
  ring

theorem mass_cut (a : ℝ) {x : ℝ} (hx : b.t ≤ x) :
    b.rightMass a x = b.weight a x*(b.front x hx).D 0 a := by
  rw [rightMass,std_moment,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  simp only [pdf,rel,b.weight_cut a hx (mem_Ioi.mp hy)]
  change b.c*(b.weight a x*(b.front x hx).factor 0 a y)*phi y =
    b.weight a x*(b.c*((b.front x hx).factor 0 a y*phi y))
  ring

theorem factor_density_int (j : ℕ) (a : ℝ) :
    Integrable (fun y => b.c*(b.factor j a y*phi y)) :=
  (gaussian_integrable_density (b.factor_int j a)).const_mul _

theorem flux_cut (a : ℝ) {x : ℝ} (hx : b.t ≤ x) :
    b.flux a x = b.weight a x*((b.front x hx).D 1 a +
      b.excess x*(b.front x hx).D 0 a) := by
  rw [flux,std_moment,std_moment,← integral_const_mul (b.excess x),
    ← integral_add ((b.front x hx).factor_density_int 1 a).integrableOn
      (((b.front x hx).factor_density_int 0 a).const_mul _).integrableOn,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change x < y at hy
  dsimp only
  rw [flow,b.change_right a (hx.trans hy.le),b.weight_cut a hx hy,
    show (1:ℕ)=0+1 by rfl,(b.front x hx).factor_step 0]
  simp only [excess,front]
  ring

end TailBridge

end
end V8.RealModel
