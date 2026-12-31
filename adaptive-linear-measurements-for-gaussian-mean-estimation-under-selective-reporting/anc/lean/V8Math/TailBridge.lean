import V8Math.TailParts
import V8Math.TiltSpan
import V8Math.SignalSecond

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

/-- A threshold and two scale parameters. The link to the selection band is
    imposed separately so the moment identities apply also to intermediate laws. -/
structure TailBridge where
  t : ℝ
  h : ℝ
  c : ℝ
  tp : 0 < t
  hp : 0 < h
  cp : 0 < c

namespace TailBridge
variable (b : TailBridge)

def excess (x : ℝ) := b.h*(x-b.t)

def factor (j : ℕ) (a x : ℝ) := b.excess x ^ j * exp (a*b.excess x)

def D (j : ℕ) (a : ℝ) := b.c * ∫ x in Ioi b.t, b.factor j a x ∂standardG

theorem excess_lp (j : ℕ) : MemLp (fun x => b.excess x ^ j) 2 standardG := by
  have hi : MemLp (fun x : ℝ => x) (↑(j*2:ℕ)) standardG :=
    memLp_id_gaussianReal' _ (ENNReal.natCast_ne_top _)
  have he : MemLp b.excess (↑(j*2:ℕ)) standardG :=
    (hi.sub (memLp_const b.t)).const_mul b.h
  apply (memLp_two_iff_integrable_sq (by unfold excess; fun_prop)).mpr
  have e (x : ℝ) : ‖b.excess x‖^(j*2) = (b.excess x^j)^2 := by
    rw [Real.norm_eq_abs,pow_mul,← abs_pow,sq_abs]
  simpa only [e] using he.integrable_norm_pow'

theorem tilt_factor (a x : ℝ) :
    exp (a*b.excess x) = exp (-(a*b.h)*b.t+(a*b.h)^2/2)*shiftLikelihood (a*b.h) x := by
  unfold excess shiftLikelihood
  rw [← exp_add]
  congr 1
  ring

theorem factor_int (j : ℕ) (a : ℝ) : Integrable (b.factor j a) standardG := by
  have hi : MemLp (fun x => exp (a*b.excess x)) 2 standardG := by
    simp_rw [b.tilt_factor]
    exact (shiftLikelihood_lp _).const_mul _
  exact (b.excess_lp j).integrable_mul hi

theorem excess_pos {x : ℝ} (hx : x ∈ Ioi b.t) : 0 < b.excess x :=
  mul_pos b.hp (sub_pos.mpr hx)

theorem factor_nonneg (j : ℕ) (a : ℝ) {x : ℝ} (hx : x ∈ Ioi b.t) :
    0 ≤ b.factor j a x := mul_nonneg (pow_nonneg (b.excess_pos hx).le _) (exp_pos _).le

theorem factor_mono (j : ℕ) {a d x : ℝ} (hx : x ∈ Ioi b.t) (ha : a ≤ d) :
    b.factor j a x ≤ b.factor j d x := by
  have h := (b.excess_pos hx).le
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha h))
    (pow_nonneg h _)

theorem D_nonneg (j : ℕ) (a : ℝ) : 0 ≤ b.D j a :=
  mul_nonneg b.cp.le (setIntegral_nonneg measurableSet_Ioi (fun _ hx => b.factor_nonneg j a hx))

theorem D_mono (j : ℕ) : Monotone (b.D j) := by
  intro a d ha
  apply mul_le_mul_of_nonneg_left _ b.cp.le
  exact setIntegral_mono_on (b.factor_int j a).integrableOn (b.factor_int j d).integrableOn
    measurableSet_Ioi (fun _ hx => b.factor_mono j hx ha)

end TailBridge

end
end V8.RealModel
