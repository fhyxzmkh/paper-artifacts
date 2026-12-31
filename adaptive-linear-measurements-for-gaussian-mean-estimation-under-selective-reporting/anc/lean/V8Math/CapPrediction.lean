import V8Math.CapGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

/-- Affine upper bounds in the three integrable quantities D, R and A.
    D is the average squared departure of the marginal likelihoods from 1.
    R is the joint residual energy on a fiber, A the fourth power of the
    scaled projected score. -/
def predX (D R A : ℝ) := D + 25/16 * R + 4/9 * A
def predZ (x D R A : ℝ) := (predX D R A + R/(14*x)) / (1-7*x/2)
def predGain (x v t D R A : ℝ) :=
  predX D R A + v^2/t * predZ x D R A + (2*v^2+t-1)*R

/-- The unused H-direction energy n² must stay on the left. -/
theorem sign_prediction_point {m s a n r : ℝ} (hm : 0 ≤ m) (hs : s^2 ≤ 1)
    (hr : (1-m)^2 + (m*s-a)^2 + n^2 ≤ r) :
    m*s^2 + n^2 ≤ predX ((m*s)^2+(1-m)^2) r (a^4) := by
  have he : (1-m)^2 ≤ r := by nlinarith only [hr,sq_nonneg (m*s-a),sq_nonneg n]
  have ha : (1-m)*a^2 ≤ 9/16*(1-m)^2 + 4/9*a^4 := by
    nlinarith only [sq_nonneg (9*(1-m)-8*a^2)]
  have ht : (1-m)^2*s^2 ≤ (1-m)^2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (sq_nonneg (1-m))
  have hb : 2*(1-m)*(m*s-a)*s ≤ (m*s-a)^2 + (1-m)^2 := by
    linarith only [ht,sq_nonneg (m*s-a-(1-m)*s)]
  have hc : m*s^2 - (m*s)^2 ≤ (1-m)^2 + (9/16*(1-m)^2 + 4/9*a^4) +
      ((m*s-a)^2+(1-m)^2) := by
    by_cases h : 0 ≤ 1-m
    · linarith only [ha,hb,ht,mul_nonneg h (sq_nonneg (s-a))]
    · have hh : m*s^2 - (m*s)^2 ≤ 0 := by
        linarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (mul_nonneg hm (sq_nonneg s))]
      exact hh.trans (by positivity)
  unfold predX
  linarith only [hc,hr,he]

theorem sign_prediction_unweighted {m s a n r x : ℝ} (hx : 0 < x) (hx' : x ≤ 0.01)
    (hm : 0 ≤ m) (hs : s^2 ≤ 1) (hr : (1-m)^2 + (m*s-a)^2 + n^2 ≤ r) :
    s^2 ≤ predZ x ((m*s)^2+(1-m)^2) r (a^4) := by
  have he : (1-m)^2 ≤ r := by nlinarith only [hr,sq_nonneg (m*s-a),sq_nonneg n]
  have hh := sign_prediction_point hm hs hr
  have haux : s^2 - m*s^2 - 7*x/2*s^2 ≤ r/(14*x) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<14*x)).mpr
    have hp := mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg x) (sq_nonneg s))
    linarith only [sq_nonneg ((1-m)-7*x*s^2),hp,he]
  unfold predZ
  rw [le_div_iff₀ (by linarith : 0 < 1-7*x/2)]
  linarith only [hh,haux,sq_nonneg n]

/-- Complete the square without dividing by a vanishing marginal density. -/
theorem shift_prediction_point {m n r : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hn : n^2 ≤ 2*m*r) (c s v : ℝ) :
    2*c*(m*s+v*n)-m*c^2 ≤ m*s^2+2*v*s*n+2*v^2*r := by
  rcases hm.eq_or_lt with h|h
  · subst m
    have e : n = 0 := by nlinarith
    rw [e]
    nlinarith [mul_nonneg (sq_nonneg v) hr]
  · apply le_of_mul_le_mul_left _ h
    linarith only [sq_nonneg (m*(c-s)-v*n),mul_le_mul_of_nonneg_left hn (sq_nonneg v)]

/-- A bound on the reduction in squared loss for *every* decoder c.
    It needs no integrability or boundedness condition on a likelihood ratio. -/
theorem joint_prediction_point {m f n a r x t : ℝ} (hm : 0 ≤ m) (hf : |f| ≤ m)
    (hr : (1-m)^2 + (f-a)^2 + n^2 ≤ r) (hn : n^2 ≤ 2*m*r)
    (hx : 0 < x) (hx' : x ≤ 0.01) (ht : 1 ≤ t) (c v : ℝ) :
    2*c*(f+v*n) - m*c^2 ≤ predGain x v t (f^2+(1-m)^2) r (a^4) := by
  obtain ⟨s,ef,hs⟩ : ∃ s : ℝ, f = m*s ∧ s^2 ≤ 1 := by
    rcases hm.eq_or_lt with h|h
    · have e : f = 0 := abs_nonpos_iff.mp (hf.trans_eq h.symm)
      exact ⟨0,by simp [e],by norm_num⟩
    · refine ⟨f/m,(mul_div_cancel₀ f h.ne').symm,?_⟩
      rw [← sq_abs,abs_div,abs_of_pos h]
      have hh := (div_le_iff₀ h).mpr (show |f| ≤ 1*m by simpa)
      nlinarith [div_nonneg (abs_nonneg f) hm]
  subst f
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have hh := shift_prediction_point hm hr0 hn c s v
  have hu := sign_prediction_point hm hs hr
  have hz := sign_prediction_unweighted hx hx' hm hs hr
  have ht0 : 0 < t := by linarith
  have hsq : 2*v*s*n ≤ v^2/t*s^2 + t*n^2 := by
    apply le_of_mul_le_mul_left _ ht0
    field_simp
    nlinarith only [sq_nonneg (v*s-t*n)]
  have hn' : n^2 ≤ r := by nlinarith only [hr,sq_nonneg (1-m),sq_nonneg (m*s-a)]
  have hzn := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ v^2/t)
  have htn := mul_le_mul_of_nonneg_left hn' (sub_nonneg.mpr ht)
  unfold predGain
  linarith only [hh,hu,hsq,hzn,htn]

end
end V8.RealModel
