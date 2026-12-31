import V8Math.PairMarginal

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def pairQ (x : ℝ) := 2*|oddGaussianTail x| - 1
def pairWeight (t x : ℝ) := 1 - 2*t*oddGaussianTail x + t^2*pairQ x

theorem pairQ_meas : Measurable pairQ := by
  have h := oddGaussianTail_meas
  unfold pairQ
  fun_prop

theorem pairQ_even (x : ℝ) : pairQ (-x) = pairQ x := by
  rw [pairQ,oddGaussianTail_odd,abs_neg,pairQ]

theorem pairQ_bound (x : ℝ) : |pairQ x| ≤ 1 := by
  unfold pairQ
  exact abs_le.mpr ⟨by linarith [abs_nonneg (oddGaussianTail x)],
    by linarith [oddGaussianTail_bound x]⟩

theorem pairWeight_meas (t : ℝ) : Measurable (pairWeight t) :=
  (measurable_const.sub (oddGaussianTail_meas.const_mul _)).add (pairQ_meas.const_mul _)

theorem oddGaussianTail_strictMono : StrictMono oddGaussianTail := by
  intro a b hab
  exact sub_lt_sub (Q_anti (neg_lt_neg hab)) (Q_anti hab)

theorem oddGaussianTail_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ oddGaussianTail x :=
  oddGaussianTail_zero.symm.trans_le (oddGaussianTail_strictMono.monotone hx)

theorem pairQ_half {x : ℝ} (hx : 0 < x) :
    (∫ y, signStep (x+y)*signStep (-x+y) ∂standardG) = -pairQ x := by
  have he (y : ℝ) : signStep (x+y)*signStep (-x+y) =
      1 - signStep (x+y) + signStep (-x+y) := by
    rw [mul_comm,show -x+y=y-x by ring,crossing_sign_product _ hx]
  have hi : Integrable (fun y => 1-signStep (x+y)) standardG :=
    (integrable_const _).sub (normal_sign_int _)
  simp_rw [he]
  rw [integral_add hi (normal_sign_int _),integral_sub (integrable_const _) (normal_sign_int _),
    integral_const,probReal_univ,one_smul,normal_sign_mean,normal_sign_mean,oddGaussianTail_odd,
    pairQ,abs_of_nonneg (oddGaussianTail_nonneg hx.le)]
  ring

theorem pairQ_formula (x : ℝ) :
    (∫ y, signStep (x+y)*signStep (-x+y) ∂standardG) = -pairQ x := by
  rcases lt_trichotomy 0 x with hp|he|hn
  · exact pairQ_half hp
  · subst x
    simp only [neg_zero,← sq,normal_sign_square,pairQ,oddGaussianTail_zero,abs_zero]
    norm_num
  · have h := pairQ_half (neg_pos.mpr hn)
    simp_rw [neg_neg,pairQ_even,mul_comm (signStep (-x+_))] at h
    exact h

theorem signWeight_pair (t x : ℝ) :
    (∫ y, signWeight t (x+y) * signWeight t (x-y) ∂standardG) = pairWeight t x := by
  have he (y : ℝ) : signWeight t (x+y)*signWeight t (x-y) =
      1-t*(signStep (x+y)-signStep (-x+y)) - t^2*(signStep (x+y)*signStep (-x+y)) := by
    rw [signWeight,signWeight,show x-y = -(-x+y) by ring,signStep_odd]
    ring
  have hi : Integrable (fun y => signStep (x+y)-signStep (-x+y)) standardG :=
    (normal_sign_int _).sub (normal_sign_int _)
  have hj : Integrable (fun y => signStep (x+y)*signStep (-x+y)) standardG :=
    (normal_sign_int _).mul_bdd (normal_sign_int _).aestronglyMeasurable
      (c := 1) (ae_of_all _ fun y => by rw [Real.norm_eq_abs];exact signStep_bound _)
  have hk : Integrable (fun y => 1-t*(signStep (x+y)-signStep (-x+y))) standardG :=
    (integrable_const _).sub (hi.const_mul _)
  simp_rw [he]
  rw [integral_sub hk (hj.const_mul _),integral_sub (integrable_const _) (hi.const_mul _),
    integral_const_mul,integral_const_mul,integral_sub (normal_sign_int _) (normal_sign_int _),
    normal_sign_mean,normal_sign_mean,oddGaussianTail_odd,pairQ_formula,integral_const,
    probReal_univ,one_smul,pairWeight]
  ring

end
end V8.RealModel
