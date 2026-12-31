import V8Math.PairProfile
import V8Math.AbsTailMoments

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem pairP_abs : (∫ x, |pairP x| ∂standardG) = 1 := by
  have he := oddGaussianTail_abs_moment 1
  simp only [pow_one] at he
  simp_rw [pairP,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [integral_const_mul,he]
  norm_num

theorem pairQ_mean : (∫ x, pairQ x ∂standardG) = 0 := by
  simp_rw [pairQ_eq]
  rw [integral_sub moments_pairP.abs.int (integrable_const _),pairP_abs,
    integral_const,probReal_univ,one_smul,sub_self]

theorem pairQ_second : (∫ x, pairQ x ^ 2 ∂standardG) = 1/3 := by
  have hi : Integrable (fun x => pairP x^2 - 2*|pairP x|) standardG :=
    (moments_pairP.int_pow 2).sub (moments_pairP.abs.int.const_mul _)
  have he (x : ℝ) : pairQ x^2 = pairP x^2 - 2*|pairP x|+1 := by
    rw [pairQ_eq,sub_sq,sq_abs]
    ring
  simp_rw [he]
  rw [integral_add hi (integrable_const _),integral_sub (moments_pairP.int_pow 2)
    (moments_pairP.abs.int.const_mul _),integral_const_mul,pairP_second,pairP_abs,
    integral_const,probReal_univ,one_smul]
  norm_num

theorem pairQ'_second : (∫ x, pairQ' x ^ 2 ∂standardG) = pairStar := by
  rw [← pairSlope_second]
  apply integral_congr_ae
  filter_upwards [normal_avoid 0] with x hx
  rw [pairQ',mul_pow,signStep_sq hx,one_mul]

theorem pairQ'_P : (∫ x, pairQ' x*pairP x ∂standardG) = pairM₀ := by
  rw [← pairM₀_integral]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only
    rw [pairQ',← pairP_sign]
    ring

theorem pairQ'_first : (∫ x, pairQ' x*x ∂standardG) = pairM₁ := by
  rw [← pairM₁_integral]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only
    rw [pairQ',← sign_abs_identity]
    ring

theorem pairQ_DP : (∫ x, pairQ x*pairDP x ∂standardG) = -pairM₀ := by
  rw [pairDP,profileQ.adjoint_zero profileP (pairP_deriv 0) pairP_zero,pairQ'_P]

theorem pairQ_quad : (∫ x, pairQ x*quadHermite x ∂standardG) = pairM₁ := by
  have he (x : ℝ) : gaussD (fun x => x) (fun _ => 1) x = -quadHermite x := by
    rw [gaussD,quadHermite]
    ring
  have hh := profileQ.adjoint_zero profileId (hasDerivAt_id' 0) rfl
  simp_rw [he,mul_neg,integral_neg,pairQ'_first] at hh
  exact neg_injective hh

theorem pairDP_quad : (∫ x, pairDP x*quadHermite x ∂standardG) = -2*pairC := by
  have he (x : ℝ) : gaussD (fun x => x) (fun _ => 1) x = -quadHermite x := by
    rw [gaussD,quadHermite]
    ring
  have hh := profileP.gram profileId
  simp_rw [he,mul_neg,integral_neg,mul_one,mul_comm (pairP _),pairP_first,pairSlope_mean] at hh
  unfold pairDP
  linarith only [hh]

theorem pairDP_second : (∫ x, pairDP x^2 ∂standardG) = 4/3+pairStar := by
  have hh := profileP.gram profileP
  simp only [← sq,pairP_second,pairSlope_second] at hh
  exact hh

theorem pairDQ_second : (∫ x, pairDQ x^2 ∂standardG) = 1/3+pairStar := by
  have hh := profileQ.gram profileQ
  simp only [← sq,pairQ_second,pairQ'_second] at hh
  exact hh

theorem pairDP_mean : (∫ x, pairDP x ∂standardG) = 0 := by
  unfold pairDP gaussD
  rw [integral_sub moments_pairSlope.int (GaussianMoments.id.mul moments_pairP).int,
    pairSlope_mean,pairP_first,sub_self]

end
end V8.RealModel
