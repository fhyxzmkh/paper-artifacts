import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Real
set_option autoImplicit false

namespace V8.RealModel
noncomputable section

/-- The second derivative of the tangent majorant in F.1. -/
def projectedCurvature (θ ψ u : ℝ) : ℝ := 2 * exp (ψ - θ * u) / cosh u ^ 3

theorem projected_curvature_pos (θ ψ u : ℝ) : 0 < projectedCurvature θ ψ u := by
  unfold projectedCurvature
  positivity

private theorem exp_abs_eq_cosh_add_abs_sinh (u : ℝ) :
    exp |u| = cosh u + |sinh u| := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (sinh_nonneg_iff.mpr h), cosh_add_sinh]
  · rw [abs_of_nonpos h, abs_of_nonpos (sinh_nonpos_iff.mpr h)]
    simpa only [sub_eq_add_neg] using (cosh_sub_sinh u).symm

theorem one_sub_tanh_sq_eq (u : ℝ) : 1 - tanh u ^ 2 = 1 / cosh u ^ 2 := by
  rw [tanh_eq_sinh_div_cosh, div_pow]
  have hc := (cosh_pos u).ne'
  field_simp [hc]
  exact cosh_sq_sub_sinh_sq u

theorem projected_curvature_le {θ ψ : ℝ} (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0) (u : ℝ) :
    projectedCurvature θ ψ u ≤ 64/27 := by
  have hu : - (θ * u) ≤ |u| := calc
    - (θ * u) ≤ |θ * u| := neg_le_abs _
    _ = |θ| * |u| := abs_mul _ _
    _ ≤ 1 * |u| := mul_le_mul_of_nonneg_right hθ (abs_nonneg _)
    _ = |u| := one_mul _
  have hpoly : 0 ≤ 2 * (|tanh u|-1/3)^2 * (|tanh u|+5/3) := by positivity
  have hc := cosh_pos u
  calc
    projectedCurvature θ ψ u ≤ 2 * exp |u| / cosh u ^ 3 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hψ, hu])) (by norm_num))
        (by positivity)
    _ = 2 * (1 + |tanh u|) * (1 - tanh u ^ 2) := by
      rw [exp_abs_eq_cosh_add_abs_sinh, one_sub_tanh_sq_eq, tanh_eq_sinh_div_cosh,
        abs_div, abs_of_pos hc]
      field_simp [hc.ne']
    _ ≤ 64/27 := by
      rw [← sq_abs (tanh u)]
      nlinarith only [hpoly]

private theorem tanh_slope (u : ℝ) : HasDerivAt tanh (1 - tanh u ^ 2) u := by
  have h := (hasDerivAt_sinh u).div (hasDerivAt_cosh u) (cosh_pos u).ne'
  convert h using 1
  · funext x
    exact tanh_eq_sinh_div_cosh x
  · rw [one_sub_tanh_sq_eq]
    congr 1
    nlinarith only [cosh_sq_sub_sinh_sq u]

theorem projected_curvature_deriv (θ ψ u : ℝ) :
    HasDerivAt (projectedCurvature θ ψ)
      (projectedCurvature θ ψ u * (-θ - 3 * tanh u)) u := by
  have hu : HasDerivAt (fun x : ℝ => ψ - θ * x) (-θ) u := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id u).const_mul θ).const_sub ψ
  have h := (hu.exp.const_mul 2).div ((hasDerivAt_cosh u).pow 3)
    (pow_ne_zero _ (cosh_pos u).ne')
  convert h using 1
  · rfl
  · simp only [projectedCurvature, tanh_eq_sinh_div_cosh, Pi.pow_apply]
    field_simp [(cosh_pos u).ne']
    ring

private theorem projected_curvature_slope_factor {θ : ℝ} (hθ : |θ| ≤ 1) (u : ℝ) :
    |-θ - 3 * tanh u| ≤ 4 := by
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_neg, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (3 : ℝ))]
  linarith only [hθ, (abs_tanh_lt_one u).le]

theorem projected_curvature_deriv_le {θ ψ : ℝ} (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0) (u : ℝ) :
    |deriv (projectedCurvature θ ψ) u| ≤ 10 := by
  rw [(projected_curvature_deriv θ ψ u).deriv, abs_mul,
    abs_of_pos (projected_curvature_pos θ ψ u)]
  exact (mul_le_mul (projected_curvature_le hθ hψ u) (projected_curvature_slope_factor hθ u)
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem projected_curvature_second_le {θ ψ : ℝ} (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0) (u : ℝ) :
    |deriv (deriv (projectedCurvature θ ψ)) u| ≤ 46 := by
  have hs : HasDerivAt (fun v => -θ - 3 * tanh v) (-3 * (1 - tanh u ^ 2)) u := by
    simpa only [neg_mul] using ((tanh_slope u).const_mul 3).const_sub (-θ)
  rw [show deriv (projectedCurvature θ ψ) =
    (fun v => projectedCurvature θ ψ v * (-θ - 3 * tanh v)) from
      funext fun v => (projected_curvature_deriv θ ψ v).deriv]
  have hprod := ((projected_curvature_deriv θ ψ u).mul hs).deriv
  change deriv (fun v => projectedCurvature θ ψ v * (-θ - 3 * tanh v)) u = _ at hprod
  rw [hprod]
  have he : projectedCurvature θ ψ u * (-θ - 3 * tanh u) * (-θ - 3 * tanh u) +
      projectedCurvature θ ψ u * (-3 * (1 - tanh u ^ 2)) =
      projectedCurvature θ ψ u * ((-θ - 3 * tanh u)^2 - 3 * (1 - tanh u^2)) := by ring
  rw [he, abs_mul, abs_of_pos (projected_curvature_pos θ ψ u)]
  have hA := pow_le_pow_left₀ (abs_nonneg _) (projected_curvature_slope_factor hθ u) 2
  have hb : 0 ≤ 3 * (1 - tanh u ^ 2) := mul_nonneg (by norm_num) (sub_nonneg.mpr (tanh_sq_lt_one u).le)
  rw [sq_abs] at hA
  have hB : |(-θ - 3 * tanh u)^2 - 3 * (1 - tanh u^2)| ≤ 19 :=
    abs_le.mpr ⟨by nlinarith only [sq_nonneg (-θ - 3 * tanh u), sq_nonneg (tanh u)],
      by linarith only [hA, hb]⟩
  exact (mul_le_mul (projected_curvature_le hθ hψ u) hB
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

end
end V8.RealModel
