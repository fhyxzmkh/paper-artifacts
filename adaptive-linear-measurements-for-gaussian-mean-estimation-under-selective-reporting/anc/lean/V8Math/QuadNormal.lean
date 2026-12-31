import V8Math.QuadSeries

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace QuadCheck

def area (x : ℝ) := (1/2-Q x)/(capBiasUnit/2)
def bell (x : ℝ) := exp (-x^2/2)

theorem bell_eq (x : ℝ) : phi x = capBiasUnit/2*bell x := by
  rw [← capBiasUnit_density,phi_eq,phi_eq,bell];simp

theorem area_zero : area 0 = 0 := by
  have h := standardG_tail_symmetry 0
  rw [neg_zero] at h
  rw [area,show Q 0 = 1/2 by linarith];simp

theorem area_deriv (x : ℝ) : HasDerivAt area (bell x) x := by
  have h := ((dQ x).const_sub (1/2)).div_const (capBiasUnit/2)
  rw [bell_eq,neg_neg,mul_div_cancel_left₀ _ (by have := biasUnit_pos;positivity)] at h
  exact h

theorem bell_error {x : ℝ} (hx : |x| ≤ 12) :
    |bell x-series 0 (-x^2/2) 401| ≤ 1/10^105 := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at h1
  have h2 : x^2/2 ≤ 72 := by linarith
  have h := mon_remainder (by positivity : 0 ≤ x^2/2)
    (by norm_num;linarith : x^2/2 ≤ ((401:ℕ):ℝ)+1)
  have he : mon (x^2/2) 401 ≤ mon 72 401 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 _) (by positivity)
  simp only [neg_div] at *
  rw [bell,neg_div,series_zero]
  exact h.trans (he.trans grid_power.le)

theorem area_error_general {n : ℕ} {x δ : ℝ} (hx : 0 ≤ x)
    (hh : ∀ y ∈ Icc 0 x, |bell y-series 0 (-y^2/2) n| ≤ δ) :
    |area x-x*series 2 (-x^2/2) n| ≤ δ*x := by
  let f (y : ℝ) := area y-y*series 2 (-y^2/2) n
  let d (y : ℝ) := bell y-series 0 (-y^2/2) n
  have hd (y : ℝ) : HasDerivAt f (d y) y := by
    simp only [f,d,series_zero,series_two]
    exact (area_deriv y).sub (tailCut_deriv n y)
  have hu (y : ℝ) (hy : y ∈ Icc 0 x) : ‖d y‖ ≤ δ := by
    rw [Real.norm_eq_abs];exact hh y hy
  have he := (convex_Icc (0:ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hd y).hasDerivWithinAt) hu (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx)
  rw [show f 0 = 0 by simp [f,area_zero],sub_zero,sub_zero,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg hx] at he
  exact he

theorem area_error {x : ℝ} (hx : x ∈ Icc (0:ℝ) 12) :
    |area x-x*series 2 (-x^2/2) 401| ≤ 1/10^105*x :=
  area_error_general hx.1 (fun _ hy => bell_error
    ((abs_of_nonneg hy.1).trans_le (hy.2.trans hx.2)))

end QuadCheck

end
end V8.RealModel
