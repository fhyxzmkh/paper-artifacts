import V8Math.OrderMarginal
import V8Math.DecayPower

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

def surv (y : ℝ) := exp (-y)

theorem surv_deriv (y : ℝ) : HasDerivAt surv (-(surv y)) y := by
  simpa only [surv,mul_neg,mul_one] using! (hasDerivAt_id' y).neg.exp

theorem surv_pos (y : ℝ) : 0 < surv y := exp_pos _

theorem surv_mem {y : ℝ} (hy : 0 ≤ y) : surv y ∈ Icc (0:ℝ) 1 :=
  ⟨(surv_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hy)⟩

theorem surv_inj : Function.Injective surv := by
  intro y z e
  exact neg_injective (exp_injective e)

theorem surv_image : surv '' Ioi (0:ℝ) = Ioo (0:ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨surv_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos hy)⟩
  intro hx
  exact ⟨-log x,neg_pos.mpr (log_neg hx.1 hx.2),by rw [surv,neg_neg,exp_log hx.1]⟩

theorem surv_change (f : ℝ → ℝ) :
    (∫ x, f x ∂uniformCoin) = ∫ y in Ioi 0, surv y*f (surv y) := by
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun y _ => (surv_deriv y).hasDerivWithinAt)
    (surv_inj.injOn (s := Ioi 0)) f
  rw [surv_image] at he
  simp_rw [abs_neg,abs_of_pos (surv_pos _),smul_eq_mul] at he
  rw [uniform_interval,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact he

theorem surv_int (f : ℝ → ℝ) :
    Integrable f uniformCoin ↔ IntegrableOn (fun y => surv y*f (surv y)) (Ioi 0) := by
  have he := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun y _ => (surv_deriv y).hasDerivWithinAt)
    (surv_inj.injOn (s := Ioi 0)) f
  rw [surv_image] at he
  simp_rw [abs_neg,abs_of_pos (surv_pos _),smul_eq_mul] at he
  rw [uniform_interval,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact he

end Ranks

end
end V8.RealModel
