import V8Math.PilotTail
import V8Math.IndependentSum

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n : ℕ} {ε : ℝ} {h : ℝ → ℝ}

theorem BandShape.second_sharp (hh : BandShape h) (he : 0 < ε) (he' : ε ≤ 1) :
    (∫ x, x^2 ∂shapeLaw ε h) ≤ 1+capBiasUnit*(1-shapeBias h)+30*ε^5 := by
  have hi := hh.uniform.mul_integrable hh.meas standardG_memLp.integrable_sq
  have hj := sign_shape.uniform.mul_integrable signStep_meas standardG_memLp.integrable_sq
  have hk := hh.delta_weight.mul_integrable hh.delta_meas standardG_memLp.integrable_sq
  have hm : (∫ x, x^2*h x ∂standardG) ≤ capBiasUnit*(1-shapeBias h)/ε + 30*ε^4 := by
    apply le_trans _ (hh.delta_second he)
    have hle (x : ℝ) : x^2*h x-x^2*signStep x ≤ x^2*|h x-signStep x| := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
    have hc := integral_mono (hi.sub' hj) hk hle
    rwa [integral_sub hi hj,signStep_second,sub_zero] at hc
  rw [hh.expect ⟨he.le,he'⟩ standardG_memLp.integrable_sq,standardG_second]
  have ht := mul_le_mul_of_nonneg_left hm he.le
  rw [mul_add,mul_div_cancel₀ _ he.ne'] at ht
  linarith only [ht]

theorem BandShape.second (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) :
    (∫ x, x^2 ∂shapeLaw ε h) ≤ 1+ε := by
  have h := (hh.compare he standardG_memLp.integrable_sq (fun x => sq_nonneg _)).2
  rwa [standardG_second,one_mul] at h

theorem pilotZ_second (hp : PilotBand n ε) (hh : BandShape h) :
    (∫ y, pilotZ n ε y ^ 2 ∂pilotLaw n ε h) =
    shapeBias h^2*(1-1/(n:ℝ)) + pilotScale n ε*(∫ x, x^2 ∂shapeLaw ε h) := by
  let _ := hh.prob hp.unit
  have he (y : Fin n → ℝ) : pilotZ n ε y = pilotCoeff n ε * ∑ i, y i := by
    rw [pilotZ,rowRead,Finset.mul_sum]
  simp_rw [he,mul_pow]
  rw [integral_const_mul,copies_second measurable_id' (hh.lp hp.unit) n,hh.mean hp.unit]
  rw [← hp.coeff_scale]
  have h₁ := hp.npos
  have h₂ := hp.pos
  have h₃ := biasUnit_pos
  unfold pilotCoeff
  generalize (∫ x, x^2 ∂shapeLaw ε h) = S
  field_simp
  ring

theorem cap_pilot (hp : PilotBand n ε) (hh : BandShape h) :
    (∫ y, pilotZ n ε y ^ 2 ∂pilotLaw n ε h) ≤
    shapeBias h^2*(1-1/(n:ℝ)) +
    pilotScale n ε*(1+capBiasUnit*(1-shapeBias h)+30*ε^5) := by
  rw [pilotZ_second hp hh]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hh.second_sharp hp.pos hp.unit.2) hp.scale_pos.le)

theorem pilotZ_variance (hp : PilotBand n ε) (hh : BandShape h) :
    (∫ y, (pilotZ n ε y-shapeBias h)^2 ∂pilotLaw n ε h) ≤ (1+ε)*pilotScale n ε := by
  let _ := hh.prob hp.unit
  rw [mean_sq_center (pilotZ_lp hp hh),pilotZ_second hp hh,pilotZ_mean hp hh]
  have hc := mul_le_mul_of_nonneg_left (hh.second hp.unit) hp.scale_pos.le
  have hn : 0 ≤ shapeBias h^2 * (1/(n:ℝ)) := by positivity
  linarith only [hc,hn]

theorem pilotZ_norm (hp : PilotBand n ε) (hh : BandShape h) :
    √(∫ y, pilotZ n ε y^2 ∂pilotLaw n ε h) < 1.009 := by
  let _ := hh.prob hp.unit
  have hv := pilotZ_variance hp hh
  rw [mean_sq_center (pilotZ_lp hp hh),pilotZ_mean hp hh] at hv
  apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1.009)).mpr
  have ht := mul_le_mul (add_le_add le_rfl hp.hi) hp.scale_bound.le
    hp.scale_pos.le (by norm_num : (0:ℝ) ≤ 1+0.01)
  have hb : shapeBias h^2 ≤ 1 := by nlinarith [hh.bias_bound,sq_abs (shapeBias h),abs_nonneg (shapeBias h)]
  linarith only [hv,ht,hb]

end
end V8.RealModel
