import V8Math.RampLaw

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def rampEnergy (ε d z : ℝ) :=
  log (shapeWeight ε (millTilt d) z) * shapeWeight ε (millTilt d) z

theorem ramp_energy_pair (ε d z : ℝ) :
    rampEnergy ε d z + rampEnergy ε d (-z) = 2 * twoPointEntropy (ε*millRamp d z) := by
  simp only [rampEnergy,shapeWeight,millTilt,millRamp_odd,neg_neg,mul_neg,← sub_eq_add_neg,
    twoPointEntropy]
  ring

theorem twoPoint_quartic {ε t : ℝ} (ht : |t| ≤ ε) (he : ε ≤ 1/2) :
    twoPointEntropy t ≤ t^2/2+ε^4/(12*(1-ε^2)) := by
  have h₀ := (abs_nonneg t).trans ht
  have h₂ : t^2 ≤ ε^2 := by nlinarith [sq_abs t,abs_nonneg t]
  have h₄ : t^4 ≤ ε^4 := by nlinarith [sq_nonneg t,sq_nonneg ε]
  have ha := (sign_entropy_error (ht.trans he)).2
  have hh : t^4/(12*(1-t^2)) ≤ ε^4/(12*(1-ε^2)) :=
    div_le_div₀ (by positivity) h₄ (by nlinarith) (by linarith only [h₂])
  unfold signEntropy signVariance at ha
  linarith only [ha,hh]

variable {ε d : ℝ}

theorem millTilt_log (he : ε ∈ Icc (0:ℝ) (1/2)) (d : ℝ) :
    UniformBound (fun x => log (shapeWeight ε (millTilt d) x)) :=
  ((millTilt_shape d).weightBound ε).log (show 0 < 1-ε by linarith [he.2])
    (fun z => ((millTilt_shape d).range he.1 z).1)

theorem ramp_energy_meas (ε d : ℝ) : Measurable (rampEnergy ε d) :=
  ((millTilt_shape d).weightMeas ε).log.mul ((millTilt_shape d).weightMeas ε)

theorem ramp_energy_int (he : ε ∈ Icc (0:ℝ) (1/2)) (d : ℝ) :
    Integrable (rampEnergy ε d) standardG :=
  ((millTilt_log he d).mul ((millTilt_shape d).weightBound ε)).integrable (ramp_energy_meas ε d)

theorem ramp_energy_bound (he : ε ∈ Icc (0:ℝ) (1/2)) (hd : 0 < d) :
    2*(∫ z, rampEnergy ε d z ∂standardG) ≤ ε^2*millQ d + ε^4/(6*(1-ε^2)) := by
  have hn : MeasurePreserving (fun z : ℝ => -z) standardG standardG := standardG_neg_preserve
  have hi := ramp_energy_int he d
  have hj : Integrable (fun z => rampEnergy ε d (-z)) standardG :=
    hn.integrable_comp_of_integrable hi
  have hb : Integrable (fun z => millRamp d z^2) standardG := by
    simp_rw [sq]
    exact ((millRamp_shape d).uniform.mul (millRamp_shape d).uniform).integrable
      ((millRamp_meas d).mul (millRamp_meas d))
  have h (z : ℝ) : rampEnergy ε d z + rampEnergy ε d (-z) ≤
      ε^2*millRamp d z^2 + ε^4/(6*(1-ε^2)) := by
    have hz : |ε*millRamp d z| ≤ ε := by
      rw [abs_mul,abs_of_nonneg he.1]
      exact mul_le_of_le_one_right he.1 (millRamp_bound d z)
    rw [ramp_energy_pair]
    have ha := twoPoint_quartic hz he.2
    rw [show ε^4/(6*(1-ε^2)) = 2*(ε^4/(12*(1-ε^2))) by
      have h₁ : 0 < 1-ε^2 := by nlinarith [he.1,he.2]
      field_simp; ring]
    linarith only [ha]
  have hr := integral_mono (hi.add hj) ((hb.const_mul (ε^2)).add (integrable_const _)) h
  simp only [Pi.add_apply] at hr
  rw [integral_add hi hj,← preserved_integral hn (ramp_energy_meas ε d),
    integral_add (hb.const_mul _) (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul] at hr
  linarith only [hr,mul_le_mul_of_nonneg_left (ramp_second_bound hd) (sq_nonneg ε)]

end
end V8.RealModel
