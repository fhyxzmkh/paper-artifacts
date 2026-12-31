import V8Math.GaussianGram
import Mathlib.Analysis.Calculus.Deriv.Abs

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def pairQ' (x : ℝ) := signStep x * pairSlope x
def pairDP := gaussD pairP pairSlope
def pairDQ := gaussD pairQ pairQ'
def pairDP' (x : ℝ) := -pairP x - 2*x*pairSlope x
def pairD2P := gaussD pairDP pairDP'
def pairD3 := gaussD quadHermite (fun x => 2*x)

theorem pairP_deriv (x : ℝ) : HasDerivAt pairP (pairSlope x) x :=
  (dOddGaussianTail x).const_mul (2:ℝ)

theorem pairSlope_deriv (x : ℝ) : HasDerivAt pairSlope (-(x*pairSlope x)) x := by
  unfold pairSlope
  convert (dTailSlope x).const_mul (2:ℝ) using 1
  ring

theorem pairP_cont : Continuous pairP :=
  continuous_iff_continuousAt.mpr fun x => (pairP_deriv x).continuousAt

theorem pairSlope_cont : Continuous pairSlope :=
  continuous_iff_continuousAt.mpr fun x => (pairSlope_deriv x).continuousAt

theorem pairP_zero : pairP 0 = 0 := by rw [pairP,oddGaussianTail_zero,mul_zero]

theorem pairP_sign (x : ℝ) : signStep x*pairP x = |pairP x| := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · have hn : pairP x ≤ 0 := by
      rw [pairP];linarith [(oddGaussianTail_strictMono hx),oddGaussianTail_zero]
    rw [signStep,ite_eq_right (not_lt.mpr hx.le),ite_eq_left hx,abs_of_nonpos hn,neg_one_mul]
  · simp [hx,pairP_zero]
  · have hp : 0 ≤ pairP x := mul_nonneg (by norm_num) (oddGaussianTail_nonneg hx.le)
    rw [signStep,ite_eq_left hx,one_mul,abs_of_nonneg hp]

theorem pairQ_eq (x : ℝ) : pairQ x = |pairP x|-1 := by
  rw [pairQ,pairP,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem pairQ_cont : Continuous pairQ := by
  rw [show pairQ = fun x => |pairP x|-1 from funext pairQ_eq]
  exact pairP_cont.abs.sub continuous_const

theorem pairQ_deriv {x : ℝ} (hx : x ≠ 0) : HasDerivAt pairQ (pairQ' x) x := by
  rw [show pairQ = fun x => |pairP x|-1 from funext pairQ_eq,pairQ',signStep]
  rcases lt_or_gt_of_ne hx with h|h
  · have hn : pairP x < 0 := by
      rw [pairP];linarith [(oddGaussianTail_strictMono h),oddGaussianTail_zero]
    rw [ite_eq_right (not_lt.mpr h.le),ite_eq_left h]
    exact ((hasDerivAt_abs_neg hn).comp x (pairP_deriv x)).sub_const 1
  · have hp : 0 < pairP x := by
      rw [pairP];linarith [(oddGaussianTail_strictMono h),oddGaussianTail_zero]
    rw [ite_eq_left h]
    exact ((hasDerivAt_abs_pos hp).comp x (pairP_deriv x)).sub_const 1

theorem pairDP_deriv (x : ℝ) : HasDerivAt pairDP (pairDP' x) x := by
  have h := (pairSlope_deriv x).sub ((hasDerivAt_id' x).mul (pairP_deriv x))
  unfold pairDP gaussD pairDP'
  convert h using 1
  ring

theorem profileP : GaussianProfile pairP pairSlope :=
  ⟨moments_pairP,moments_pairSlope,pairP_cont,fun x _ => pairP_deriv x⟩

theorem profileQ : GaussianProfile pairQ pairQ' :=
  ⟨moments_pairQ,moments_signStep.mul moments_pairSlope,pairQ_cont,fun _ hx => pairQ_deriv hx⟩

theorem profileDP : GaussianProfile pairDP pairDP' :=
  ⟨profileP.gaussD_moments,moments_pairP.neg.sub
    ((GaussianMoments.id.scale 2).mul moments_pairSlope),
    continuous_iff_continuousAt.mpr fun x => (pairDP_deriv x).continuousAt,
    fun x _ => pairDP_deriv x⟩

theorem profileQuad : GaussianProfile quadHermite (fun x => 2*x) := by
  refine ⟨moments_quad,GaussianMoments.id.scale _,by unfold quadHermite;fun_prop,?_⟩
  intro x _
  unfold quadHermite
  have h : HasDerivAt (fun x : ℝ => x^2) (2*x) x := by
    simpa [Pi.pow_def] using (hasDerivAt_id' x).pow 2
  exact h.sub_const 1

theorem profileId : GaussianProfile (fun x => x) (fun _ => 1) :=
  ⟨GaussianMoments.id,GaussianMoments.const _,continuous_id,fun x _ => hasDerivAt_id' x⟩

theorem pairD2P_eq (x : ℝ) :
    pairD2P x = (x^2-1)*pairP x-3*x*pairSlope x := by
  unfold pairD2P pairDP' pairDP gaussD
  ring

theorem pairD3_eq (x : ℝ) : pairD3 x = -x^3+3*x := by
  unfold pairD3 gaussD quadHermite
  ring

end
end V8.RealModel
