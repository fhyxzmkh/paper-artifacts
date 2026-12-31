import V8Math.CapInterpolate

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {k δ : ℝ}

theorem log_quadratic_convex (hk : 0 < k) :
    ConvexOn ℝ (Ici k) (fun x => Real.log x + x^2 / (2*k^2)) := by
  have hd (x : ℝ) (hx : x ∈ Ici k) :
      HasDerivAt (fun t => Real.log t + t^2/(2*k^2)) (x⁻¹ + x/k^2) x := by
    have h := (Real.hasDerivAt_log (hk.trans_le hx).ne').add
      (((hasDerivAt_id' x).pow 2).div_const (2*k^2))
    convert h using 1
    norm_num
    ring
  apply MonotoneOn.convexOn_of_deriv (convex_Ici _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx y hy hxy
  have hx' : k ≤ x := interior_subset hx
  have hy' : k ≤ y := interior_subset hy
  rw [(hd x hx').deriv,(hd y hy').deriv]
  have hx0 := hk.trans_le hx'
  have hy0 := hk.trans_le hy'
  have hv : k^2 ≤ x*y := by rw [sq]; exact mul_le_mul hx' hy' hk.le hx0.le
  have hnon := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hv)
  field_simp
  nlinarith only [hnon]

theorem log_prefactor_bound (hk : 0 < k) (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    Real.log (k+δ) - ((1-δ)*Real.log k + δ*Real.log (k+1)) ≤ 1/(8*k^2) := by
  have hv := (log_quadratic_convex hk).2 (show k ∈ Ici k by simp) (show k+1 ∈ Ici k by
    simp) (sub_nonneg.mpr hu) hd (by ring)
  simp only [smul_eq_mul,show (1-δ)*k+δ*(k+1) = k+δ by ring] at hv
  have he : (1-δ)*(Real.log k + k^2/(2*k^2)) + δ*(Real.log (k+1)+(k+1)^2/(2*k^2)) -
      (Real.log (k+δ)+(k+δ)^2/(2*k^2)) =
      δ*(1-δ)/(2*k^2) - (Real.log (k+δ) - ((1-δ)*Real.log k + δ*Real.log (k+1))) := by ring
  have h : δ*(1-δ)/(2*k^2) ≤ (1/4)/(2*k^2) :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (δ-1/2)]) (by positivity)
  rw [show (1:ℝ)/4/(2*k^2) = 1/(8*k^2) by ring] at h
  linarith only [hv,he,h]

theorem capD_prefactor (hk : 0 < k) (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    (k+δ)/(k^(1-δ)*(k+1)^δ) ≤ Real.exp (1/(8*k^2)) := by
  have hk1 : 0 < k+1 := by linarith
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_rpow hk,Real.log_rpow hk1]
  exact log_prefactor_bound hk hd hu

end
end V8.RealModel
