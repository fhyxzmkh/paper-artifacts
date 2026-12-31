import V8Math.PowerEndpoints
import V8Math.GaussianChi
import V8Math.PairScoreVariance

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def quadHermite (x : ℝ) := x^2-1

theorem quadHermite_lp : MemLp quadHermite 2 standardG :=
  (standardG_power_lp 2).sub (memLp_const (1:ℝ))

theorem quadHermite_tilt (t : ℝ) :
    (∫ x, quadHermite x * shiftLikelihood t x ∂standardG) = t^2 := by
  simp_rw [mul_comm _ (shiftLikelihood _ _)]
  rw [shiftLikelihood_integral t (f := quadHermite) (by unfold quadHermite;fun_prop)]
  have he (x : ℝ) : quadHermite (x+t) = x^2+2*t*x+(t^2-1) := by
    unfold quadHermite
    ring
  have hx := (standardG_memLp.integrable (by norm_num)).const_mul (2*t)
  have hi : Integrable (fun y : ℝ => y^2+2*t*y) standardG :=
    standardG_memLp.integrable_sq.add hx
  simp_rw [he]
  rw [integral_add hi (integrable_const _),integral_add standardG_memLp.integrable_sq hx,
    integral_const_mul,integral_id_gaussianReal,standardG_second,integral_const,probReal_univ,one_smul]
  ring

theorem normalCoeff_quad :
    normalCoeff quadHermite_lp = fun n => if n = 2 then √2 else 0 := by
  apply tiltSeries_unique (normalCoeff_transform quadHermite_lp)
  intro t
  rw [quadHermite_tilt]
  apply (hasSum_ite_eq 2 (t^2)).congr_fun
  intro n
  by_cases h : n=2
  · subst n
    norm_num [tiltSeriesTerm,Nat.factorial]
    field_simp
  · simp [h]

theorem normalCoeff_two {f : ℝ → ℝ} (hf : MemLp f 2 standardG) :
    √2*normalCoeff hf 2 = ∫ x, quadHermite x * f x ∂standardG := by
  have h := normalCoeff_pair quadHermite_lp hf
  rw [normalCoeff_quad] at h
  simp only [ite_mul,zero_mul] at h
  apply HasSum.unique _ h
  simpa using
    (hasSum_single (f := fun n => if n = 2 then √2*normalCoeff hf n else 0) 2
      (fun _ hn => by simp [hn]))

theorem quadHermite_second : (∫ x, quadHermite x ^ 2 ∂standardG) = 2 := by
  have h := normalCoeff_two quadHermite_lp
  simp only [normalCoeff_quad,ite_true,← sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h
  simpa only [sq] using h.symm

theorem signalExcess_moment_two {t : ℝ} (ht : |t| ≤ 1) :
    (∫ y, y^2 * signalExcess t y ∂standardG) = -(t*capBiasUnit)^2 := by
  have hm := signSignal_second ht
  rw [signSignal_density,integral_withDensity_eq_integral_toReal_smul
    (signalLikelihood_meas t).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hm
  have h0 (y : ℝ) : (ENNReal.ofReal (signalLikelihood t y)).toReal = signalLikelihood t y :=
    ENNReal.toReal_ofReal (signalLikelihood_nonneg ht _)
  simp_rw [h0,smul_eq_mul,mul_comm (signalLikelihood _ _)] at hm
  have hi : Integrable (fun y => y^2 * signalLikelihood t y) standardG :=
    (standardG_power_lp 2).integrable_mul (signalLikelihood_lp t)
  simp_rw [signalExcess,mul_sub,mul_one]
  rw [integral_sub hi standardG_memLp.integrable_sq,hm,standardG_second]
  ring

theorem signalCoeff_two {t : ℝ} (ht : |t| ≤ 1) :
    √2*normalCoeff (signalExcess_lp t) 2 = -(t*capBiasUnit)^2 := by
  rw [normalCoeff_two]
  have hi : Integrable (fun y => y^2 * signalExcess t y) standardG :=
    (standardG_power_lp 2).integrable_mul (signalExcess_lp t)
  simp_rw [quadHermite,sub_mul,one_mul]
  rw [integral_sub hi ((signalExcess_lp t).integrable (by norm_num)),
    signalExcess_moment_two ht,signalExcess_mean ht,sub_zero]

end
end V8.RealModel
