import Paper.GaussianTaylorEnclosure
import Paper.GaussianSurvivalCalculus
import Paper.RationalBall
import Paper.GaussianFirstCertificate

set_option autoImplicit false
set_option maxRecDepth 1600
set_option maxHeartbeats 1000000

namespace Paper

open Set Metric MeasureTheory
open scoped BigOperators NNReal

def gaussianExpBall (x : ℚ) : RationalBall :=
  (∑ j ∈ Finset.range 64, x^j/(j.factorial : ℚ),(8 : ℚ)^64/(Nat.factorial 64 : ℚ)*2)

theorem gaussianExpBall_covers (x : ℚ) (hx : |x| ≤ 8) :
    (gaussianExpBall x).Covers (Real.exp (x : ℝ)) := by
  unfold RationalBall.Covers gaussianExpBall
  push_cast
  exact abs_exp_sub_gaussianExpSeries (by exact_mod_cast hx)

def gaussianIntegratedExpBall (x : ℚ) : RationalBall :=
  (∑ j ∈ Finset.range 64, (-(1/2 : ℚ))^j*(x^(2*j+1)/((2*j : ℕ)+1 : ℚ))/(j.factorial : ℚ),
    (8 : ℚ)^64/(Nat.factorial 64 : ℚ)*2*|x|)

theorem gaussianIntegratedExpBall_covers (x : ℚ) (hx : |x| ≤ 4) :
    (gaussianIntegratedExpBall x).Covers (gaussianExponentialIntegral (x : ℝ)) := by
  have hEval : ((gaussianIntegratedExpBall x).1 : ℝ) = gaussianIntegratedExpSeries (x : ℝ) := by
    unfold gaussianIntegratedExpBall gaussianIntegratedExpSeries
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hErr : ((gaussianIntegratedExpBall x).2 : ℝ) = gaussianExpError*|(x : ℝ)| := by
    unfold gaussianIntegratedExpBall gaussianExpError
    push_cast
    rfl
  unfold RationalBall.Covers
  rw [hEval,hErr]
  exact abs_gaussianExponentialIntegral_sub_series (by exact_mod_cast hx)

def gaussianNormalizerBall : RationalBall :=
  (0.39894228040143267794,0.00000000000000000001)

theorem gaussianNormalizerBall_covers :
    gaussianNormalizerBall.Covers ((Real.sqrt (2*Real.pi))⁻¹) := by
  let κ := (Real.sqrt (2*Real.pi))⁻¹
  let lo : ℝ := 0.39894228040143267793
  let hi : ℝ := 0.39894228040143267795
  have hπ : 0 < 2*Real.pi := by positivity
  have hκ : 0 < κ := by unfold κ; positivity
  have hκ₂ : κ^2*(2*Real.pi) = 1 := by
    unfold κ
    rw [inv_pow,Real.sq_sqrt hπ.le,inv_mul_cancel₀ hπ.ne']
  have hL : lo^2*(2*Real.pi) ≤ 1 := by
    have he : 2*Real.pi ≤ 2*(3.14159265358979323847 : ℝ) :=
      mul_le_mul_of_nonneg_left Real.pi_lt_d20.le (by norm_num)
    exact (mul_le_mul_of_nonneg_left he (sq_nonneg lo)).trans (by norm_num [lo])
  have hU : 1 ≤ hi^2*(2*Real.pi) := by
    have he : 2*(3.14159265358979323846 : ℝ) ≤ 2*Real.pi :=
      mul_le_mul_of_nonneg_left Real.pi_gt_d20.le (by norm_num)
    exact (by norm_num [hi] : (1 : ℝ) ≤ hi^2*(2*(3.14159265358979323846 : ℝ))).trans
      (mul_le_mul_of_nonneg_left he (sq_nonneg hi))
  have hLower : lo ≤ κ := by
    have hl : lo^2 ≤ κ^2 := by
      by_contra! hc
      exact (mul_lt_mul_of_pos_right hc hπ).not_ge (hL.trans_eq hκ₂.symm)
    by_contra! hn
    have hp : 0 < lo+κ := by change 0 < 0.39894228040143267793+κ; positivity
    nlinarith only [hl,mul_pos (sub_pos.mpr hn) hp]
  have hUpper : κ ≤ hi := by
    have hu : κ^2 ≤ hi^2 := by
      by_contra! hc
      exact (mul_lt_mul_of_pos_right hc hπ).not_ge (hκ₂.trans_le hU)
    by_contra! hn
    have hp : 0 < κ+hi := by change 0 < κ+0.39894228040143267795; positivity
    nlinarith only [hu,mul_pos (sub_pos.mpr hn) hp]
  change |κ-(gaussianNormalizerBall.1 : ℝ)| ≤ (gaussianNormalizerBall.2 : ℝ)
  norm_num [gaussianNormalizerBall]
  dsimp [lo,hi] at hLower hUpper
  exact abs_le.mpr ⟨by linarith only [hLower],by linarith only [hUpper]⟩

def gaussianDensityBall (x : ℚ) : RationalBall :=
  gaussianNormalizerBall.mul (gaussianExpBall (-(1/2 : ℚ)*x^2))

theorem gaussianDensityBall_covers (x : ℚ) (hx : |x| ≤ 4) :
    (gaussianDensityBall x).Covers (standardGaussianDensity (x : ℝ)) := by
  have he : |(-(1/2 : ℚ))*x^2| ≤ 8 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg x)]
    have hs := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at hs
    norm_num at hs ⊢
    linarith only [hs]
  have h := RationalBall.covers_mul gaussianNormalizerBall_covers (gaussianExpBall_covers _ he)
  rw [standardGaussianDensity_eq]
  push_cast at h
  exact h

def gaussianSurvivalBall (x : ℚ) : RationalBall :=
  (RationalBall.point (1/2)).sub (gaussianNormalizerBall.mul (gaussianIntegratedExpBall x))

theorem gaussianSurvivalBall_covers (x : ℚ) (hx : |x| ≤ 4) :
    (gaussianSurvivalBall x).Covers (gaussianSurvival (x : ℝ)) := by
  have h := RationalBall.covers_sub (RationalBall.covers_point (1/2))
    (RationalBall.covers_mul gaussianNormalizerBall_covers (gaussianIntegratedExpBall_covers x hx))
  rw [gaussianSurvival_eq_half_sub_integral]
  simp only [standardGaussianDensity_eq,intervalIntegral.integral_const_mul]
  push_cast at h
  exact h

theorem RationalBall.covers_of_lipschitz {f : ℝ → ℝ} (hL : LipschitzWith 1 f)
    (A : RationalBall) {x : ℝ} {r a : ℚ} (hA : A.Covers (f (r : ℝ)))
    (hx : |x-(r : ℝ)| ≤ (a : ℝ)) :
    RationalBall.Covers (A.1,A.2+a) (f x) := by
  have h := (hL.dist_le_mul x (r : ℝ))
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at h
  change |f x-(A.1 : ℝ)| ≤ ((A.2+a : ℚ) : ℝ)
  push_cast
  rw [show f x-(A.1 : ℝ) = (f x-f (r : ℝ))+(f (r : ℝ)-(A.1 : ℝ)) by ring]
  have hA' : |f (r : ℝ)-(A.1 : ℝ)| ≤ (A.2 : ℝ) := hA
  exact (abs_add_le _ _).trans ((add_le_add (h.trans hx) hA').trans_eq (add_comm _ _))

theorem gaussianMomentCapacity_one_mem_of_bracket {R l u : ℝ} (hR : 1 < R)
    (hl : 0 ≤ l) (hlu : l ≤ u) (hL : 0 ≤ gaussianFirstResidual R l)
    (hU : gaussianFirstResidual R u ≤ 0) :
    gaussianMomentCapacity 1 R ∈ Icc l u := by
  have hCont : Continuous (gaussianFirstResidual R) := by
    unfold gaussianFirstResidual
    exact ((continuous_standardGaussianDensity.sub (continuous_id.mul continuous_gaussianSurvival)).const_mul
      (R-1)).sub continuous_id
  obtain ⟨c,hc,hzero⟩ := intermediate_value_Icc' hlu hCont.continuousOn
    (show (0 : ℝ) ∈ Icc (gaussianFirstResidual R u) (gaussianFirstResidual R l) from ⟨hU,hL⟩)
  rwa [gaussianMomentCapacity_one_of_root hR (hl.trans hc.1) hzero]

end Paper

