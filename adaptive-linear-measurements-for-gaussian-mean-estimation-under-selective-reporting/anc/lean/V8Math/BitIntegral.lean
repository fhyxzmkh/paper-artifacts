import V8Math.BitSwitch

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem positive_integral_max {g : ℝ → ℝ} {t : ℝ} (hi : Integrable g)
    (hh : ∀ z, 0 < g z ↔ t < z) {E : Set ℝ} (he : MeasurableSet E) :
    (∫ z in E, g z) ≤ ∫ z in Ioi t, g z := by
  rw [← integral_indicator he,← integral_indicator measurableSet_Ioi]
  apply integral_mono (hi.indicator he) (hi.indicator measurableSet_Ioi)
  intro z
  by_cases h : t < z
  · by_cases hz : z ∈ E <;> simp [hz,h,((hh z).mpr h).le]
  · have hu : g z ≤ 0 := le_of_not_gt (fun k => h ((hh z).mp k))
    by_cases hz : z ∈ E <;> simp [hz,h,hu]

namespace PrivateBit

def left (t : ℝ) := 1.5*Q (t+1)
def right (t : ℝ) := 0.5*Q (t+0.59)
def support (l t : ℝ) := right t/l-left t
def linearValue (l a p q c d : ℝ) := (q/2)/l-1.5*p + a*(d/2-1.5*c)

theorem intK (l : ℝ) : Integrable (K l) :=
  ((integrable_gaussianPDFReal _ _).div_const _).sub ((integrable_gaussianPDFReal _ _).const_mul _)

theorem intJ : Integrable J :=
  ((integrable_gaussianPDFReal _ _).const_mul _).sub ((integrable_gaussianPDFReal _ _).div_const _)

theorem intJoint (l : ℝ) : Integrable (jointKernel l) :=
  (intK _).sub (intJ.const_mul _)

theorem event_density (x : ℝ) {E : Set ℝ} (he : MeasurableSet E) :
    (∫ z in E, gaussianPDFReal x 1 z) = eventProb x E := by
  rw [eventProb_density _ he,integral_indicator he]

theorem K_value (l : ℝ) {E : Set ℝ} (he : MeasurableSet E) :
    (∫ z in E, K l z) = (eventProb (-0.59) E/2)/l-1.5*eventProb (-1) E := by
  unfold K
  rw [integral_sub ((integrable_gaussianPDFReal _ _).integrableOn.div_const _)
    ((integrable_gaussianPDFReal _ _).integrableOn.const_mul _),integral_div,
    integral_const_mul,event_density _ he,event_density _ he,div_mul_eq_div_div]

theorem J_value {E : Set ℝ} (he : MeasurableSet E) :
    (∫ z in E, J z) = 1.5*eventProb 0.661 E-eventProb 1 E/2 := by
  unfold J
  rw [integral_sub ((integrable_gaussianPDFReal _ _).integrableOn.const_mul _)
    ((integrable_gaussianPDFReal _ _).integrableOn.div_const _),integral_div,
    integral_const_mul,event_density _ he,event_density _ he]

theorem joint_value (l : ℝ) {E : Set ℝ} (he : MeasurableSet E) :
    (∫ z in E, jointKernel l z) = linearValue l (alpha l)
      (eventProb (-1) E) (eventProb (-0.59) E) (eventProb 0.661 E) (eventProb 1 E) := by
  unfold jointKernel
  rw [integral_sub (intK l).integrableOn (intJ.integrableOn.const_mul _),integral_const_mul,
    K_value _ he,J_value he,linearValue]
  ring

theorem K_tail (l t : ℝ) : (∫ z in Ioi t, K l z) = support l t := by
  rw [K_value _ measurableSet_Ioi,eventProb_tail,eventProb_tail,support,left,right]
  ring_nf

theorem J_tail : 0 ≤ ∫ z in Ioi 3.78, J z := by
  rw [J_value measurableSet_Ioi,eventProb_tail,eventProb_tail,
    show (3.78:ℝ)-0.661 = 3.119 by norm_num,show (3.78:ℝ)-1 = 2.78 by norm_num]
  linarith [upper_site_change]

theorem joint_tail {l : ℝ} (hl : 1 ≤ l) :
    (∫ z in Ioi (cut l), jointKernel l z) ≤ support l (cut l) := by
  unfold jointKernel
  rw [integral_sub (intK l).integrableOn (intJ.integrableOn.const_mul _),
    integral_const_mul,K_tail]
  apply sub_le_self
  by_cases hr : r l < 3.78
  · rw [cut,max_eq_right hr.le]
    exact mul_nonneg (alpha_range hl).1 J_tail
  · rw [alpha,ite_eq_right hr,zero_mul]

theorem support_nonneg {l : ℝ} (hl : 1 ≤ l) : 0 ≤ support l (cut l) := by
  refine le_trans ?_ (joint_tail hl)
  apply setIntegral_nonneg measurableSet_Ioi
  exact fun x hx => ((positive_region hl x).mpr hx).le

end PrivateBit

end
end V8.RealModel
