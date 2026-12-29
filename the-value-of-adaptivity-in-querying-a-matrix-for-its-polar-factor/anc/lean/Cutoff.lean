import Constants
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Real
namespace Polar
noncomputable section

lemma defect_mono : Monotone (fun x : ℝ => x - cos x) := by
  intro x y h
  have a := (abs_le.mp (abs_cos_sub_cos_le y x)).2
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at a
  dsimp
  linarith

/- Shift the threshold equation to a small argument. The envelopes below
are independent of the Taylor implementation in bounds.py. -/
theorem angle_window {θ : ℝ} (eq : θ - sin (2*θ)/2 = π/10) :
    0.81337 < θ ∧ θ < 0.81338 := by
  let x := 2*θ-π/2
  have hc : cos x = sin (2*θ) := by
    rw [← sin_add_pi_div_two]
    dsimp [x]
    rw [sub_add_cancel]
  have e : x - cos x = -(3*π/10) := by
    unfold x at *
    linarith only [eq,hc]
  have ha : 0.05595 < x := by
    by_contra! bad
    have h := defect_mono bad
    change x - cos x ≤ _ - cos _ at h
    have a := cos_bound (x:=0.05595) (by norm_num)
    rw [abs_of_pos (by norm_num : (0:ℝ)<0.05595)] at a
    linarith only [h,e,(abs_le.mp a).1,pi_lt_d6]
  have hb : x < 0.05596 := by
    by_contra! bad
    have h := defect_mono bad
    change _ - cos _ ≤ x - cos x at h
    have a := cos_bound (x:=0.05596) (by norm_num)
    rw [abs_of_pos (by norm_num : (0:ℝ)<0.05596)] at a
    linarith only [h,e,(abs_le.mp a).2,pi_gt_d6]
  unfold x at ha hb
  constructor <;> linarith only [ha,hb,pi_gt_d6,pi_lt_d6]

lemma angle_tan : (0.3526:ℝ) < tan 0.33915 := by
  have c := cos_bound (x:=0.33915) (by norm_num)
  rw [abs_of_pos (by norm_num : (0:ℝ)<0.33915)] at c
  have pos : 0 < cos 0.33915 := by linarith only [(abs_le.mp c).1]
  rw [tan_eq_sin_div_cos, lt_div_iff₀ pos]
  linarith only [(abs_le.mp c).2,sin_gt_sub_cube (x:=0.33915) (by norm_num)]

theorem cutoff_bounds {θ : ℝ} (eq : θ - sin (2*θ)/2 = π/10) :
    0.97 < √2 * cos θ ∧
    20/π * (3/2 * arctan (tan θ / 3) - θ/2) < 0.65 := by
  obtain ⟨ha,hb⟩ := angle_window eq
  have hp := pi_gt_d6
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo (by constructor <;> linarith)
  have h : 0.472 < cos θ ^ 2 := by
    have hk := sin_lt (x:=2*θ-π/2) (by linarith [pi_lt_d6])
    rw [sin_sub_pi_div_two,cos_two_mul] at hk
    linarith
  constructor
  · have hsq : (0.97:ℝ)^2 < (√2*cos θ)^2 := by
      rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      linarith
    nlinarith only [hsq, show (0:ℝ) ≤ √2*cos θ by positivity]
  · have t : tan θ / 3 < 0.3526 := by
      rw [tan_eq_sin_div_cos,div_lt_iff₀ (by norm_num : (0:ℝ)<3), div_lt_iff₀ hc]
      nlinarith only [sin_sq_add_cos_sq θ, h, hc]
    have v : arctan (tan θ / 3) < 0.33915 := by
      have k := arctan_strictMono (t.trans angle_tan)
      rw [arctan_tan (by linarith) (by linarith)] at k
      exact k
    rw [div_mul_eq_mul_div, div_lt_iff₀ pi_pos]
    linarith only [hp,ha,v]

theorem strict_band {θ r : ℝ} (eq : θ - sin (2*θ)/2 = π/10)
    (hr : 0 ≤ r) (hr' : r ≤ 1/10) :
    2/27 + (20/π * (3/2 * arctan (tan θ / 3) - θ/2)-4/9)/4 +
      3*π*r*(1+r/(0.97)^2)/(64*(0.97)^3) < (0.144:ℝ)
    ∧ (0.147:ℝ) < 3*π/64 :=
  separation_constants hr hr' (by linarith only [(cutoff_bounds eq).2])

end
end Polar

#print axioms Polar.defect_mono
#print axioms Polar.angle_window
#print axioms Polar.angle_tan
#print axioms Polar.cutoff_bounds
#print axioms Polar.strict_band
