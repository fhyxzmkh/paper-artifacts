import V8Math.CapWindow
import V8Math.CubicExp

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def windowY (t : ℝ) := 1/corrSd t

def windowP (s y : ℝ) := (2/3)*s*(y-1) - (2/27)*s^2*(y^3-1)
    + s^3/81*(4/5*(y^5-1) - 1/3*(y^3-1))

def windowP' (s y : ℝ) := (2/3)*s - (2/9)*s^2*y^2 + s^3/81*(4*y^4-y^2)

def windowD (s t : ℝ) := windowP' s (windowY t) * (t/corrSd t^3)

theorem windowY_deriv {t : ℝ} (ht : |t| ≤ 0.8) :
    HasDerivAt windowY (t/corrSd t^3) t := by
  have hp := corrSd_pos ht
  have hd := (hasDerivAt_const t (1:ℝ)).fun_div (corrSd_deriv ht) hp.ne'
  convert hd using 1
  · rfl
  · field_simp
    ring

theorem windowP_deriv (s y : ℝ) : HasDerivAt (windowP s) (windowP' s y) y := by
  have h := hasDerivAt_id' y
  have ht := (((h.sub_const 1).const_mul (2/3*s)).sub
    (((h.pow 3).sub_const 1).const_mul (2/27*s^2))).add
    (((((h.pow 5).sub_const 1).const_mul (4/5)).sub
      (((h.pow 3).sub_const 1).const_mul (1/3))).const_mul (s^3/81))
  convert ht using 1
  · rfl
  · unfold windowP'
    norm_num
    ring

theorem windowD_deriv (s : ℝ) {t : ℝ} (ht : |t| ≤ 0.8) :
    HasDerivAt (fun x => windowP s (windowY x)) (windowD s t) t :=
  (windowP_deriv s _).comp t (windowY_deriv ht)

theorem window_small {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/3)) : |t| ≤ 0.8 := by
  rw [abs_of_nonneg ht.1]
  exact ht.2.trans (by norm_num)

theorem windowD_cont (s : ℝ) : ContinuousOn (windowD s) (Icc 0 (1/3)) := by
  have hc : ContinuousOn corrSd (Icc 0 (1/3)) := by unfold corrSd; fun_prop
  have hn (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/3)) := (corrSd_pos (window_small hx)).ne'
  have hy : ContinuousOn windowY (Icc 0 (1/3)) := continuousOn_const.div hc hn
  have hp : Continuous (windowP' s) := by unfold windowP'; fun_prop
  exact (hp.comp_continuousOn hy).mul (continuousOn_id.div (hc.pow 3)
    (fun x hx => pow_ne_zero 3 (hn x hx)))

theorem windowD_integral (s : ℝ) :
    (∫ t in (0:ℝ)..1/3, windowD s t) = windowP s (3/√8) := by
  have hm : uIcc (0:ℝ) (1/3) = Icc 0 (1/3) := uIcc_of_le (by norm_num)
  have hc : IntervalIntegrable (windowD s) volume 0 (1/3) :=
    (show ContinuousOn (windowD s) (uIcc 0 (1/3)) by rw [hm];exact windowD_cont s).intervalIntegrable
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => windowP s (windowY x)) (f' := windowD s)
    (fun t ht => windowD_deriv s (window_small (hm ▸ ht))) hc
  have ha : windowY 0 = 1 := by simp [windowY,corrSd]
  have hb : windowY (1/3) = 3/√8 := by
    rw [windowY,corrSd,show (1:ℝ)-(1/3)^2 = 8/3^2 by norm_num,
      Real.sqrt_div (by norm_num),Real.sqrt_sq (by norm_num),div_div_eq_mul_div,one_mul]
  rw [hd,hb,ha,show windowP s 1 = 0 by simp [windowP],sub_zero]

end
end V8.RealModel
