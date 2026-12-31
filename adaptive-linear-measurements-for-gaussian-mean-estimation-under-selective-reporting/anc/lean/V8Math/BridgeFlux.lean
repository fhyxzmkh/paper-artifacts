import V8Math.BridgeSlide

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

def flux (a x : ℝ) := ∫ y in Ioi x, b.flow a y
def speed (a x : ℝ) := b.flux a x / b.pdf a x

theorem flow_cont (a : ℝ) : Continuous (b.flow a) :=
  (continuous_const.mul (b.change_cont a)).mul phi_cont

theorem flux_deriv (a x : ℝ) : HasDerivAt (b.flux a) (-(b.flow a x)) x := by
  have e : b.flux a = fun y => b.flux a 0 - ∫ v in (0:ℝ)..y, b.flow a v := by
    funext y
    have h := intervalIntegral.integral_interval_add_Ioi
      ((b.flow_int a).integrableOn (s := Ioi 0)) ((b.flow_int a).integrableOn (s := Ioi y))
    unfold flux
    linarith
  rw [e]
  have hc := b.flow_cont a
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 x) hc.stronglyMeasurable.stronglyMeasurableAtFilter
    (hc.continuousAt (x := x))
  simpa using hd.const_sub (b.flux a 0)

theorem flux_cont (a : ℝ) : Continuous (b.flux a) :=
  continuous_iff_continuousAt.mpr fun x => (b.flux_deriv a x).continuousAt

theorem speed_meas (a : ℝ) : Measurable (b.speed a) :=
  (b.flux_cont a).measurable.div (b.pdf_meas a)

theorem flow_expect (a : ℝ) (g : ℝ → ℝ) :
    (∫ x, g x*b.flow a x) = b.c*∫ x, g x*b.change a x ∂standardG := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0),← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [flow,phi,smul_eq_mul]
  ring

theorem flow_zero (a : ℝ) : (∫ x, b.flow a x) = 0 := by
  simpa only [one_mul,(b.change_moments a).mass] using b.flow_expect a (fun _ => 1)

theorem flow_first (a : ℝ) : (∫ x, x*b.flow a x) = 0 :=
  (b.flow_expect a id).trans (b.change_moments a).first

theorem pdf_neg (a x : ℝ) : b.pdf a (-x) = b.pdf (-a) x := by
  simp [pdf,rel,b.weight_neg,phi_eq]

theorem flow_neg (a x : ℝ) : b.flow a (-x) = -b.flow (-a) x := by
  simp [flow,b.change_neg,phi_eq]

theorem flux_neg (a x : ℝ) : b.flux a (-x) = b.flux (-a) x := by
  have h := integral_add_compl (measurableSet_Ioi (a := -x)) (b.flow_int a)
  rw [b.flow_zero,compl_Ioi,← integral_comp_neg_Ioi x] at h
  simp_rw [b.flow_neg,integral_neg] at h
  unfold flux
  linarith

theorem speed_neg (a x : ℝ) : b.speed a (-x) = b.speed (-a) x := by
  rw [speed,b.flux_neg,b.pdf_neg,speed]

end TailBridge

end
end V8.RealModel
