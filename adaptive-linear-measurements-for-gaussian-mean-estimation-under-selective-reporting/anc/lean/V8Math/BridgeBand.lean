import V8Math.BridgeLaw
import V8Math.LogRisk

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

structure Calibrated (ε : ℝ) : Prop where
  range : ε ∈ Icc (0:ℝ) (1/2)
  width : b.h*b.t = radius ε
  scale : b.c = exp (center ε-b.h^2/2)

def ratio (ε a x : ℝ) := exp (center ε+(log (b.weight a x)-a*b.h*x))

theorem ratio_meas (ε a : ℝ) : Measurable (b.ratio ε a) := by
  have := (b.weight_moments a).meas
  unfold ratio
  fun_prop

theorem in_range {ε z : ℝ} (he : ε ∈ Icc (0:ℝ) (1/2)) (hz : |z| ≤ radius ε) :
    exp (center ε+z) ∈ Icc (1-ε) (1+ε) := by
  obtain ⟨h₀,h₁⟩ := he
  have l : 0 < 1-ε := by linarith
  have r : 0 < 1+ε := by linarith
  rw [abs_le,radius,log_div r.ne' l.ne'] at hz
  rw [mem_Icc,← log_le_iff_le_exp l,← le_log_iff_exp_le r,center,
    show 1-ε^2 = (1-ε)*(1+ε) by ring,log_mul l.ne' r.ne']
  constructor <;> linarith

variable {b} {l a ε : ℝ}

theorem Safe.ratio_range (hs : b.Safe l) (hc : b.Calibrated ε) (ha : |a| ≤ 1) (x : ℝ) :
    b.ratio ε a x ∈ Icc (1-ε) (1+ε) :=
  in_range hc.range ((hs.log_band ha x).trans_eq hc.width)

theorem Safe.at_endpoint (hs : b.Safe l) (hc : b.Calibrated ε) (ha : |a| = 1) :
    InBand (a*b.h) ε (b.law a) := by
  refine ⟨hs.prob ha.le,b.ratio ε a,b.ratio_meas _ _,ae_of_all _ (hs.ratio_range hc ha.le),?_⟩
  rw [gaussian_shift_density,← withDensity_mul _
    (shiftLikelihood_meas _).ennreal_ofReal (b.ratio_meas ε a).ennreal_ofReal]
  apply withDensity_congr_ae
  apply ae_of_all
  intro x
  have ha2 : a^2 = 1 := by rw [← sq_abs,ha,one_pow]
  change ENNReal.ofReal (b.rel a x) =
    ENNReal.ofReal (shiftLikelihood (a*b.h) x)*ENNReal.ofReal (b.ratio ε a x)
  rw [← ENNReal.ofReal_mul (show 0 ≤ shiftLikelihood (a*b.h) x from (exp_pos _).le),
    rel,hc.scale,shiftLikelihood,ratio,← exp_add,mul_pow,ha2,
    show a*b.h*x-1*b.h^2/2+(center ε+(log (b.weight a x)-a*b.h*x)) =
      center ε-b.h^2/2+log (b.weight a x) by ring,exp_add,exp_log (hs.positive ha.le x)]

theorem Safe.bands (hs : b.Safe l) (hc : b.Calibrated ε) :
    InBand b.h ε (b.law 1) ∧ InBand (-b.h) ε (b.law (-1)) := by
  exact ⟨by simpa using hs.at_endpoint hc (abs_one (α := ℝ)),
    by simpa using hs.at_endpoint hc (show |(-1:ℝ)| = 1 by norm_num)⟩

end TailBridge

end
end V8.RealModel
