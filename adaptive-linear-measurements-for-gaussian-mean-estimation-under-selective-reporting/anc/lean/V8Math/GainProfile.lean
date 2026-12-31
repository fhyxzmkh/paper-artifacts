import V8Math.GainLinear
import V8Math.GainFloor

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

structure GainProfile (f : ℝ → ℝ) (I D : ℝ) : Prop where
  lp : MemLp f 2 standardG
  odd : ∀ x, f (-x) = -f x
  floor : ∀ x, 0 < x → -D ≤ f x
  sign : (∫ x, f x*signStep x ∂standardG) = -I
  pos : 0 ≤ D

theorem raw_profile : GainProfile rawSignScore signVariance 1 := by
  refine ⟨rawSignScore_lp,raw_score_odd,?_,raw_sign_moment,zero_le_one⟩
  intro x hx
  rw [rawSignScore,signStep,ite_eq_left hx]
  linarith [mul_pos biasUnit_pos hx]

theorem gain_profile : GainProfile gainF gainInfo (3-capBiasUnit) :=
  ⟨gainF_lp,gainF_odd,fun _ h => gainF_floor h,gainF_sign,by linarith [biasUnit_bounds.2.2.2]⟩

def gainMixed (a x : ℝ) := gainF x+a*rawSignScore x

theorem mixed_profile {a : ℝ} (ha : 0 ≤ a) :
    GainProfile (gainMixed a) (gainInfo+a*signVariance) (3-capBiasUnit+a) := by
  refine ⟨gainF_lp.add (rawSignScore_lp.const_mul a),?_,?_,?_,add_nonneg gain_profile.pos ha⟩
  · intro x
    rw [gainMixed,gainMixed,gainF_odd,raw_score_odd]
    ring
  · intro x hx
    unfold gainMixed
    linarith only [gainF_floor hx,mul_le_mul_of_nonneg_left (raw_profile.floor _ hx) ha]
  · have he (x) : gainMixed a x*signStep x =
        gainF x*signStep x+a*(rawSignScore x*signStep x) := by unfold gainMixed;ring
    have hi : Integrable (fun x => gainF x*signStep x) standardG :=
      gainF_lp.integrable_mul signStep_lp
    have hj : Integrable (fun x => rawSignScore x*signStep x) standardG :=
      rawSignScore_lp.integrable_mul signStep_lp
    simp_rw [he]
    rw [integral_add hi (hj.const_mul _),integral_const_mul,gainF_sign,raw_sign_moment]
    ring

end
end V8.RealModel
