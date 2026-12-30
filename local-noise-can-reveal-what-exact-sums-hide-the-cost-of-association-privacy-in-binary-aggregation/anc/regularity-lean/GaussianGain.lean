import Channel
import Paper.GaussianClaims
import Paper.GaussianSurvivalCalculus
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Paper MeasureTheory
namespace Sprint

theorem eps_pos (p : Budget) : 0 < p.eps := by
  have h : 0 < 1-p.a := by linarith [p.small]
  exact Real.log_pos ((lt_div_iff₀ h).mpr (by linarith [p.pos]))

lemma phi_bound (x : ℝ) : standardGaussianDensity x ≤ 2/5 := by
  rw [standardGaussianDensity_eq]
  have hp : 25/8 < Real.pi := (by norm_num : (25:ℝ)/8 < 3.14159265358979323846).trans Real.pi_gt_d20
  have h : 5/2 ≤ Real.sqrt (2*Real.pi) := by
    nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi),
      Real.sqrt_nonneg (2*Real.pi),hp]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
     (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg x))) (by positivity)).trans ?_
  rw [mul_one,inv_le_iff_one_le_mul₀ (by positivity)]
  linarith

lemma survival_low (x : ℝ) (hx : 0 ≤ x) : 1/2 - 2/5*x ≤ gaussianSurvival x := by
  have g : LipschitzWith (2/5) gaussianSurvival := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun z => (hasDerivAt_gaussianSurvival z).differentiableAt) ?_
    intro z
    change ‖deriv gaussianSurvival z‖ ≤ ((2/5 : NNReal) : ℝ)
    rw [(hasDerivAt_gaussianSurvival z).deriv,norm_neg,Real.norm_eq_abs,
      abs_of_nonneg (standardGaussianDensity_nonneg z)]
    simpa using phi_bound z
  have e := g.dist_le_mul 0 x
  rw [Real.dist_eq,Real.dist_eq,gaussianSurvival_zero,zero_sub,abs_neg,abs_of_nonneg hx] at e
  push_cast at e
  linarith [(abs_le.mp e).2]

theorem M_upper (p : Budget) :
    0 ≤ gaussianMomentValue p.eps 1 ∧ gaussianMomentValue p.eps 1 ≤ (5/6)*p.a := by
  let m := gaussianMomentValue p.eps 1
  have h := (gaussianFirstResidual_eq_zero_iff_momentValue (eps_pos p) m).2 rfl
  have hp := p.pos
  have hs := p.small
  have h1 : 0 < 1-p.a := by linarith
  have e : Real.exp p.eps = (1+p.a)/(1-p.a) := Real.exp_log (by positivity)
  rw [gaussianFirstResidual,e] at h
  field_simp at h
  have hn : 0 ≤ gaussianSurvival m := by unfold gaussianSurvival; exact integral_nonneg fun _ => zero_le_one
  have hm : 0 ≤ m := by
    by_contra! hh
    nlinarith only [h,mul_neg_of_neg_of_pos hh h1,
      mul_nonneg hp.le (standardGaussianDensity_nonneg m),
      mul_nonpos_of_nonneg_of_nonpos hp.le (mul_nonpos_of_nonpos_of_nonneg hh.le hn)]
  have h2 : m ≤ 1/5 := by
    by_contra! hh
    nlinarith only [h,mul_lt_mul_of_pos_right hh h1,hs,
      mul_le_mul_of_nonneg_left (phi_bound m) hp.le,
      mul_nonneg hp.le (mul_nonneg hm hn)]
  refine ⟨hm,?_⟩
  change m ≤ _
  have g : m^2 ≤ 1/25 := by nlinarith
  nlinarith only [h,hp,mul_le_mul_of_nonneg_left g hp.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (survival_low m hm) hm) hp.le,
    mul_le_mul_of_nonneg_left (phi_bound m) hp.le]

#print axioms M_upper
end Sprint
