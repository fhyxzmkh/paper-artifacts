import V8Math.PhiRadial
import Mathlib.MeasureTheory.Function.JacobianOneDim

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def dampedRadius (q r : ℝ) := Real.exp (-q*r^2)/r
def laplaceTail (q t : ℝ) := ∫ y in Ioi (1:ℝ), Real.exp (-q*y*t^2)/y

theorem laplaceTail_meas (q : ℝ) : Measurable (laplaceTail q) := by
  have h : Measurable (fun p : ℝ × ℝ => Real.exp (-q*p.2*p.1^2)/p.2) := by fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ).restrict (Ioi 1))).measurable

theorem laplaceTail_nonneg (q t : ℝ) : 0 ≤ laplaceTail q t :=
  setIntegral_nonneg measurableSet_Ioi fun _ hy => div_nonneg (Real.exp_pos _).le
    (le_trans zero_le_one (le_of_lt hy))

theorem laplaceTail_change (q : ℝ) {u : ℝ} (hu : 0 < u) :
    laplaceTail q u = 2 * ∫ r in Ioi u, dampedRadius q r := by
  let f := fun r : ℝ => r^2/u^2
  let g := fun y : ℝ => Real.exp (-q*y*u^2)/y
  have hd (r) (_ : r ∈ Ioi u) : HasDerivWithinAt f (2*r/u^2) (Ioi u) r := by
    apply HasDerivAt.hasDerivWithinAt
    have ha := (((hasDerivAt_id' r).pow 2).div_const (u^2))
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.pow_apply] at ha
    exact ha
  have hm : MonotoneOn f (Ioi u) := by
    intro a ha b _ hab
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hu.trans ha).le hab _) (sq_nonneg _)
  have he : f '' Ioi u = Ioi (1:ℝ) := by
    ext y
    constructor
    · rintro ⟨r,hr,rfl⟩
      have hr' : u < r := hr
      change 1 < r^2/u^2
      rw [one_lt_div (by positivity : 0 < u^2)]
      nlinarith
    · intro hy
      have hy' : 1 < y := hy
      have h0 : 0 < y := by linarith
      have h1 : 1 < √y := by
        nlinarith [Real.sq_sqrt h0.le,Real.sqrt_nonneg y]
      refine ⟨u*√y,show u < u*√y from by nlinarith,?_⟩
      unfold f
      rw [mul_pow,Real.sq_sqrt h0.le]
      field_simp
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hd hm g
  rw [he] at h
  refine h.trans ?_
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have h0 : 0 < r := hu.trans hr
  simp only [smul_eq_mul,g,f,dampedRadius]
  rw [show -q*(r^2/u^2)*u^2 = -q*r^2 by field_simp]
  field_simp

theorem green_tail_radial {q : ℝ} (hq : 2 ≤ q) {f : ℝ → ℂ} (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) :
    let G := fun u => (u*circleEnergy (capEntire f) q u)*laplaceTail q u
    Integrable G positiveAxis ∧ capPhi f q-1 = q^2/π*∫ u, G u ∂positiveAxis := by
  let F := capEntire f
  let g := fun u => u*circleEnergy F q u
  have hp : 0 < q := by linarith
  have hF := capEntire_differentiable hf
  obtain ⟨hi,he⟩ := capPhi_tail hq hf hm
  have ha : ∀ᵐ u ∂positiveAxis, 0 < u := ae_restrict_mem measurableSet_Ioi
  let c := 2*q^2/π
  have hc : 0 < c := by unfold c; positivity
  have hs : (fun u => circleSlope F q u * radiusSurvival q u) =ᵐ[positiveAxis]
      fun u => c * (dampedRadius q u * ∫ t in Ioo (0:ℝ) u, g t) := by
    filter_upwards [ha] with u hu
    rw [circleSlope_positiveRadius hF hq hu,radiusSurvival,dampedRadius]
    unfold c g F
    ring
  have hh : Integrable (fun u => dampedRadius q u * ∫ t in Ioo (0:ℝ) u, g t) positiveAxis := by
    have h := (hi.congr hs).const_mul c⁻¹
    simpa only [inv_mul_cancel_left₀ hc.ne'] using h
  have hg : Continuous g := continuous_id.mul (circleEnergy_cont hF hq)
  have md : Measurable (dampedRadius q) := by unfold dampedRadius; fun_prop
  obtain ⟨hj,hj'⟩ := positive_triangle md hg.measurable
    (fun _ hu => div_nonneg (Real.exp_pos _).le hu.le)
    (fun _ hu => mul_nonneg hu.le (circleEnergy_nonneg _ _ _))
    (fun _ _ => hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self) hh
  have hu : (fun u => g u*laplaceTail q u) =ᵐ[positiveAxis]
      fun u => 2*(g u*∫ r in Ioi u, dampedRadius q r) := by
    filter_upwards [ha] with u hu
    rw [laplaceTail_change q hu,mul_left_comm]
  refine ⟨(hj.const_mul 2).congr hu.symm,?_⟩
  rw [he,integral_congr_ae hs,integral_const_mul,hj']
  change c * _ = q^2/π * ∫ u, g u*laplaceTail q u ∂positiveAxis
  rw [integral_congr_ae hu,integral_const_mul]
  unfold c
  ring

end
end V8.RealModel
