import V8Math.SwitchPowers

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem groupT_mean : (∫ p, groupT p ∂groupG) = 0 := by
  have hi : Integrable (fun p : Group3 => switchT p.1 p.2) groupG := switchT_lp.integrable
  rw [preserved_integral turnPair_preserving groupT_meas]
  simp_rw [groupT_rotate]
  rw [integral_prod _ hi]
  simp_rw [switchT_first,capScore_mean]

theorem groupT_second : (∫ p, groupT p^2 ∂groupG) = capInfo := by
  have hi : Integrable (fun p : Group3 => switchT p.1 p.2 ^ 2) groupG :=
    switchT_lp.second.integrable_sq
  have hj : Integrable (fun p : ℝ × ℝ => capH p.1 p.2 ^ 2) planeG :=
    capH_plane_lp.second.integrable_sq
  have hk : IntegrableOn (fun v => pairScoreVariance-capW v) windowSet standardG :=
    (continuous_const.sub capW_cont).integrableOn_Icc
  rw [preserved_integral turnPair_preserving (groupT_meas.pow_const (2:ℕ))]
  simp_rw [groupT_rotate]
  rw [integral_prod _ hi]
  simp_rw [switchT_second]
  rw [integral_add hj.integral_prod_left (integrable_indicator_iff windowSet_meas |>.mpr hk),
    integral_indicator windowSet_meas,← integral_prod _ hj,capH_plane_two,capInfo]

theorem groupT_fourth :
    (∫ p, groupT p^4 ∂groupG) ≤
      (2+windowProb)*capFourthExact + 6*pairScoreVariance^2 + 6*pairScoreVariance*capVFour := by
  have hi : Integrable (fun p : Group3 => switchT p.1 p.2 ^ 4) groupG := switchT_lp.int_four
  have hj : Integrable (fun p : ℝ × ℝ => capH p.1 p.2 ^ 4) planeG := capH_plane_lp.int_four
  have hk : Integrable (windowSet.indicator (fun _ => capFourthExact)) standardG :=
    (integrable_const _).indicator windowSet_meas
  have hl : Integrable (fun v => (∫ x, capH v x ^ 4 ∂standardG) +
      windowSet.indicator (fun _ => capFourthExact) v) standardG := hj.integral_prod_left.add hk
  have hm := (capScore_fourLp 4).second.integrable_sq.const_mul (6*pairScoreVariance)
  rw [preserved_integral turnPair_preserving (groupT_meas.pow_const (4:ℕ))]
  simp_rw [groupT_rotate]
  rw [integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (hl.add hm) (fun v => switchT_fourth v)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hl hm,integral_add hj.integral_prod_left hk,← integral_prod _ hj,
    integral_indicator windowSet_meas,setIntegral_const,smul_eq_mul,capH_plane_four,
    integral_const_mul,windowProb,capVFour]
  exact le_of_eq (by ring)

theorem groupT_centered_norm :
    √(∫ p, (groupT p^2-capInfo)^2 ∂groupG) < 0.355 := by
  apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 0.355)).mpr
  rw [mean_sq_center groupT_lp.square,groupT_second]
  simp_rw [← pow_mul,show (2:ℕ)*2=4 from rfl]
  have hp : 0 ≤ pairScoreVariance := by linarith [pairScoreVariance_sharp]
  have hv : 0 ≤ capVFour := integral_nonneg (fun _ => sq_nonneg _)
  have hq : 0 ≤ capFourthExact := by
    rw [← capScore_fourth_exact]
    exact integral_nonneg (fun x => show 0 ≤ capScore 2 x^4 by positivity)
  have hw : 0 ≤ windowProb := measureReal_nonneg
  have h1 := mul_le_mul (add_le_add (le_refl (2:ℝ)) windowProb_bound)
    capFourthExact_bound.le hq (by norm_num)
  have h2 := pow_le_pow_left₀ hp pairScoreVariance_band.2.le 2
  have h3 := mul_le_mul pairScoreVariance_band.2.le capVFour_bound hv (by norm_num)
  have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.13716510) capInfo_bounds.1.le 2
  linarith only [h1,h2,h3,h4,groupT_fourth]

end
end V8.RealModel
