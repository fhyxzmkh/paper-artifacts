import V8Math.PairGramBasic

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem pairP_slope_mix :
    (∫ x, x*(pairP x*pairSlope x) ∂standardG) = pairStar/2 := by
  have hi := moments_pairP.mul moments_pairSlope
  have hj := GaussianMoments.id.mul hi
  have hk := moments_pairSlope.pow 2
  have hd (x : ℝ) : HasDerivAt (fun t => pairP t*pairSlope t)
      (pairSlope x^2-x*(pairP x*pairSlope x)) x := by
    convert (pairP_deriv x).mul (pairSlope_deriv x) using 1
    ring
  have hh := gaussian_stein hi.int (hk.sub hj).int hj.int hd
  rw [integral_sub hk.int hj.int,pairSlope_second] at hh
  linarith only [hh]

theorem pairSlope_linear :
    (∫ x, x^2*pairSlope x ∂standardG) = pairC/2 := by
  have hi := GaussianMoments.id.mul moments_pairSlope
  have hj := (GaussianMoments.id.pow 2).mul moments_pairSlope
  let g := fun x => pairSlope x-2*(x^2*pairSlope x)
  have hg : GaussianMoments g := moments_pairSlope.sub (hj.scale _)
  have hd (x : ℝ) : HasDerivAt (fun t => t*pairSlope t) (x*(x*pairSlope x)+g x) x := by
    convert (hasDerivAt_id' x).mul (pairSlope_deriv x) using 1
    unfold g
    ring
  have hh := gaussian_integrate_parts hi.int hg.int hd
  unfold g at hh
  rw [integral_sub moments_pairSlope.int (hj.int.const_mul _),pairSlope_mean,
    integral_const_mul] at hh
  linarith only [hh]

theorem pairSlope_square_mix :
    (∫ x, x^2*pairSlope x^2 ∂standardG) = pairStar/3 := by
  have hi := GaussianMoments.id.mul (moments_pairSlope.pow 2)
  have hj := (GaussianMoments.id.pow 2).mul (moments_pairSlope.pow 2)
  let g := fun x => pairSlope x^2-3*(x^2*pairSlope x^2)
  have hg : GaussianMoments g := (moments_pairSlope.pow _).sub (hj.scale _)
  have hd (x : ℝ) : HasDerivAt (fun t => t*pairSlope t^2) (x*(x*pairSlope x^2)+g x) x := by
    convert (hasDerivAt_id' x).mul ((pairSlope_deriv x).pow 2) using 1
    unfold g
    norm_num
    ring
  have hh := gaussian_integrate_parts hi.int hg.int hd
  unfold g at hh
  rw [integral_sub (moments_pairSlope.int_pow 2) (hj.int.const_mul _),pairSlope_second,
    integral_const_mul] at hh
  linarith only [hh]

theorem pairDP'_second :
    (∫ x, pairDP' x^2 ∂standardG) = 4/3+(10/3)*pairStar := by
  have hi := GaussianMoments.id.mul (moments_pairP.mul moments_pairSlope)
  have hj := (GaussianMoments.id.pow 2).mul (moments_pairSlope.pow 2)
  have hk := (moments_pairP.pow 2).add (hi.scale 4)
  have he (x : ℝ) : pairDP' x^2 =
      pairP x^2 + 4*(x*(pairP x*pairSlope x)) + 4*(x^2*pairSlope x^2) := by
    unfold pairDP'
    ring
  simp_rw [he]
  rw [integral_add hk.int (hj.int.const_mul _),
    integral_add (moments_pairP.int_pow 2) (hi.int.const_mul _),
    integral_const_mul,integral_const_mul,pairP_second,pairP_slope_mix,pairSlope_square_mix]
  ring

theorem pairDP'_linear :
    (∫ x, pairDP' x*(2*x) ∂standardG) = -4*pairC := by
  have hi := GaussianMoments.id.mul moments_pairP
  have hj := (GaussianMoments.id.pow 2).mul moments_pairSlope
  have he (x : ℝ) : pairDP' x*(2*x) = (-2)*(x*pairP x) - 4*(x^2*pairSlope x) := by
    unfold pairDP'
    ring
  simp_rw [he]
  rw [integral_sub (hi.int.const_mul _) (hj.int.const_mul _),integral_const_mul,integral_const_mul,
    pairP_first,pairSlope_linear]
  ring

theorem pairQ'_DP' :
    (∫ x, pairQ' x*pairDP' x ∂standardG) = -pairM₀ - 2*pairM₂ := by
  have hi := profileQ.slopes.mul moments_pairP
  have hj := GaussianMoments.id.abs.mul (moments_pairSlope.pow 2)
  have he (x : ℝ) : pairQ' x*pairDP' x =
      -(pairQ' x*pairP x)-2*(|x| * pairSlope x^2) := by
    rw [pairDP',pairQ',← sign_abs_identity]
    ring
  simp_rw [he]
  rw [integral_sub hi.neg.int (hj.int.const_mul _),integral_neg,integral_const_mul,
    pairQ'_P,pairM₂_integral]

end
end V8.RealModel
