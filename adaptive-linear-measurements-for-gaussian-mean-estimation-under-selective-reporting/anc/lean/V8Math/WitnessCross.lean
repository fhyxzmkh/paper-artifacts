import V8Math.WitnessLaw

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace ThreePiece

def offset := (Real.log 0.93 - (0.3:ℝ)^2)/2
def curvature : ℝ := (1/0.93-1)/2
def baseLog (x : ℝ) := (Real.log (weight x) + offset) + 0.3*x + curvature*x^2
def shiftLog (x : ℝ) := bias^2/(2*0.93) - (bias/0.93)*x

theorem baseLog_eq (x : ℝ) :
    baseLog x = Real.log (weight x) + Real.log witnessSD - logShape x := by
  rw [baseLog,offset,curvature,witnessSD,Real.log_sqrt (by norm_num),logShape]
  ring

theorem log_center {x : ℝ} (hx : x ∈ innerSet) : baseLog x = Real.log factor := by
  rw [baseLog_eq,weight_center hx,ratio,Real.log_mul (div_pos factor_pos sd_pos).ne'
    (Real.exp_pos _).ne',Real.log_div factor_pos.ne' sd_pos.ne',Real.log_exp]
  ring

theorem log_meas : Measurable baseLog := by
  have h := weight_meas
  unfold baseLog
  fun_prop

theorem log_weight_int : Integrable (fun x => Real.log (weight x)) latent := by
  refine Integrable.of_bound weight_meas.log.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  obtain ⟨hl,hu⟩ := weight_band x
  rw [Real.norm_eq_abs,abs_le]
  have h₁ := Real.log_le_log (show (0:ℝ) < 0.5 by norm_num) (show 0.5 ≤ weight x by linarith)
  have h₂ := Real.log_le_log (weight_pos x) (show weight x ≤ 1.5 by linarith)
  exact ⟨by linarith [logRight.1],by linarith [logLeft.2]⟩

theorem second_lp : MemLp (fun x => x) 2 latent := memLp_id_gaussianReal' _ (by norm_num)

theorem baseLog_int : Integrable baseLog law := by
  apply law_integrable
  exact ((log_weight_int.add (integrable_const _)).add
    ((second_lp.integrable (by norm_num)).const_mul _)).add (second_lp.integrable_sq.const_mul _)

theorem shiftLog_int : Integrable shiftLog law := by
  let _ := law_prob
  exact (integrable_const _).sub (id_int.const_mul _)

theorem baseLog_tail {S : Set ℝ} (hs : MeasurableSet S) {a : ℝ}
    (ha : ∀ x ∈ S, weight x = a) :
    (∫ x in S, baseLog x ∂latent) = (Real.log a + offset)*latent.real S +
      0.3*(∫ x in S, x ∂latent) + curvature*(∫ x in S, x^2 ∂latent) := by
  have hi := (second_lp.integrable (by norm_num)).integrableOn (s := S)
  have hj := second_lp.integrable_sq.integrableOn (s := S)
  have hk : IntegrableOn (fun x => Real.log a + offset + 0.3*x) S latent :=
    (integrable_const _).add (hi.const_mul _)
  have e : EqOn baseLog (fun x => Real.log a + offset + 0.3*x + curvature*x^2) S := by
    intro x hx
    rw [baseLog,ha x hx]
  rw [setIntegral_congr_fun hs e,integral_add hk (hj.const_mul _),
    integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,integral_const_mul,
    setIntegral_const,smul_eq_mul,mul_comm (latent.real S)]

theorem baseLog_mean : (∫ x, baseLog x ∂law) =
    (1-outside)*Real.log factor+leftMass*Real.log 1.5+rightMass*Real.log 0.5+
      outside*offset + 0.3*tailFirst + curvature*tailSecond := by
  have hl : ∀ x ∈ leftSet, weight x = 1.5 := by
    intro x hx
    rw [weight,ite_eq_left (mem_Iio.mp hx)]
  have hr : ∀ x ∈ rightSet, weight x = 0.5 := by
    intro x hx
    rw [weight,ite_eq_right (show ¬ x < -1.2 by linarith [mem_Ioi.mp hx]),ite_eq_left (mem_Ioi.mp hx)]
  have hc : EqOn baseLog (fun _ => Real.log factor) innerSet := fun _ hx => log_center hx
  rw [law_split baseLog_int,baseLog_tail measurableSet_Iio hl,baseLog_tail measurableSet_Ioi hr,
    setIntegral_congr_fun measurableSet_Icc hc,setIntegral_const,smul_eq_mul,inside_moments.1,
    ← mul_assoc factor,center_mass,← outside_moments.1,← outside_moments.2,
    outside,← left_moments.1,← right_moments.1]
  ring

theorem log_mean : (∫ x, baseLog x + shiftLog x ∂law) = divergence := by
  let _ := law_prob
  rw [integral_add baseLog_int shiftLog_int,baseLog_mean]
  unfold shiftLog
  rw [integral_sub (integrable_const _) (id_int.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul,law_mean,divergence,offset,curvature]
  ring

end ThreePiece

end
end V8.RealModel
