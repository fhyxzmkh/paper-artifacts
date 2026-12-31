import V8Math.SteinDomination
import V8Math.SteinField

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def fluxShift (t d a x : ℝ) := millFlux t d (x-a)/rampPDF t d x
def fluxRate (t d a x : ℝ) := (x-a)*rampShift t d a x

theorem fluxShift_meas {t : ℝ} (ht : |t| ≤ 0.012) (d a : ℝ) : Measurable (fluxShift t d a) := by
  have h : Continuous (millFlux t d) :=
    continuous_iff_continuousAt.mpr fun x => (millFlux_derivative ht d x).continuousAt
  exact (h.measurable.comp (measurable_id'.sub_const _)).div (rampPDF_cont _ _).measurable

theorem flux_derivative {t : ℝ} (ht : |t| ≤ 0.012) (d x a : ℝ) :
    HasDerivAt (fun b => fluxShift t d b x) (fluxRate t d a x) a := by
  have h : HasDerivAt (fun b => millFlux t d (x-b))
      (-( (x-a)*rampPDF t d (x-a)) * (-1)) a :=
    (millFlux_derivative ht d (x-a)).comp a ((hasDerivAt_id' a).const_sub x)
  convert h.div_const (rampPDF t d x) using 1
  · rfl
  unfold fluxRate rampShift
  ring

namespace RampField
variable {I : Type} [Fintype I] (r : RampField I)

theorem kernel_shift (d : ℝ) (i : I) (a : ℝ) {f : (I → ℝ) → ℝ} (mf : Measurable f) :
    (∫ x, f (x+a • unitRow i)*r.kernel d i x ∂r.law d) =
    ∫ x, f x*fluxShift (r.level i) d a (x i) ∂r.law d := by
  let v := a • unitRow i
  have mg : Measurable (fun x => f x*r.kernel d i (x-v)) :=
    mf.mul ((r.kernel_meas d i).comp (measurable_id'.sub_const v))
  have h := r.translate_test d v mg
  simp only [add_sub_cancel_right] at h
  rw [h]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  have he : v i = a := by simp [v,unitRow]
  dsimp only
  rw [kernel,Pi.sub_apply,he,shift_one,rampShift,fluxShift,mul_assoc,← mul_div_assoc,
    millKappa_density (r.bound _)]

omit [Fintype I] in
theorem kernel_rate_bound {d a : ℝ} (ha : |a| ≤ 1) (i : I) (x : I → ℝ) :
    |fluxRate (r.level i) d a (x i)| ≤ rampMajorant (r.level i) d (x i) :=
  ramp_majorant (r.bound i) ha d (x i)

end RampField

end
end V8.RealModel
