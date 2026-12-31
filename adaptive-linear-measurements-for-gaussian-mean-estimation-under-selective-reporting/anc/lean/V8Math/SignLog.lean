import V8Math.PaperWeak
import V8Math.BayesRank

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def twoPointEntropy (t : ℝ) := ((1+t)*log (1+t)+(1-t)*log (1-t))/2
def signEntropy (t : ℝ) := twoPointEntropy t-(t*capBiasUnit)^2/2

theorem signLog_bdd (t : ℝ) : UniformBound (fun x => log (signWeight t x)) := by
  refine ⟨|log (1+t)|+|log (1-t)|,by positivity,fun x => ?_⟩
  dsimp only [signWeight,signStep]
  split_ifs <;> simp
  positivity

theorem signLog_expect {t : ℝ} (ht : |t| ≤ 1) :
    (∫ x, log (signWeight t x) ∂signBase t) = twoPointEntropy t := by
  let a := ((1-t)*log (1-t)-(1+t)*log (1+t))/2
  have he : (fun x => signWeight t x * log (signWeight t x)) =ᵐ[standardG]
      fun x => twoPointEntropy t + a*signStep x := by
    filter_upwards [normal_avoid 0] with y hy
    rcases lt_or_gt_of_ne hy with h|h
    · simp only [signWeight,signStep,ite_eq_right h.not_gt,ite_eq_left h,mul_neg_one,
        sub_neg_eq_add,twoPointEntropy,a]
      ring
    · simp only [signWeight,signStep,ite_eq_left h,mul_one,twoPointEntropy,a]
      ring
  rw [signBase,integral_withDensity_eq_integral_toReal_smul (signWeight_meas _).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun x => ENNReal.toReal_ofReal (signWeight_nonneg ht x),smul_eq_mul]
  rw [integral_congr_ae he,integral_add (integrable_const _) (signStep_integrable.const_mul _),
    integral_const,integral_const_mul,probReal_univ,one_smul,signStep_integral,mul_zero,add_zero]

theorem signLog_shift {t : ℝ} (ht : |t| ≤ 1) :
    (∫ x, log (signWeight t (x-t*capBiasUnit)) ∂signSignal t) = twoPointEntropy t := by
  have hm : Measurable (fun x => log (signWeight t (x-t*capBiasUnit))) :=
    ((signWeight_meas _).comp (measurable_id'.sub_const _)).log
  rw [signSignal,integral_map (measurable_id'.add_const _).aemeasurable hm.aestronglyMeasurable]
  simp_rw [add_sub_cancel_right]
  exact signLog_expect ht

theorem signalLog_formula {t : ℝ} (ht : |t| ≤ 1/2) (x : ℝ) :
    log (signalLikelihood t x) = t*capBiasUnit*x - (t*capBiasUnit)^2/2 +
      log (signWeight t (x-t*capBiasUnit)) := by
  have h : 0 < signWeight t (x-t*capBiasUnit) := by
    linarith [(signWeight_bound ht (x-t*capBiasUnit)).1]
  rw [signalLikelihood,shiftLikelihood,log_mul (exp_pos _).ne' h.ne',log_exp]

end
end V8.RealModel
