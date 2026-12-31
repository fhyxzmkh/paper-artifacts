import V8Math.PilotShift

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n : ℕ} {ε : ℝ} {h : ℝ → ℝ}

theorem pilot_m1 (hp : PilotBand n ε) (hh : BandShape h) :
    (∫ y, pilotZ n ε y-1 ∂goodLaw n ε h) ≤ 1/10^16 := by
  let _ := hh.prob hp.unit
  have hi := (pilotZ_lp hp hh).integrable (by norm_num)
  have he := (abs_lt.mp (pilotGood_mean_error hp hh)).2
  have hm := pilotGood_tail hp hh
  rw [probReal_compl_eq_one_sub (pilotGood_meas n ε h)] at hm
  unfold goodLaw at he ⊢
  rw [integral_sub hi.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul]
  linarith only [hm,he,(abs_le.mp hh.bias_bound).2]

theorem pilot_m2 (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    (∫ y, |pilotZ n ε y-1|^2 ∂goodLaw n ε h) ≤ 0.017 := by
  let _ := hh.prob hp.unit
  have hg := pilot_abs_int hp hh 1 2
  have hi := setIntegral_le_integral (s := pilotGood n ε h) hg
    (ae_of_all _ fun y => sq_nonneg _)
  refine hi.trans ?_
  simp_rw [sq_abs]
  have hv := pilotZ_variance hp hh
  rw [mean_sq_center (pilotZ_lp hp hh),pilotZ_mean hp hh] at hv ⊢
  have htop := mul_le_mul (add_le_add le_rfl hp.hi) hp.scale_bound.le hp.scale_pos.le
    (by norm_num : (0:ℝ) ≤ 1+0.01)
  have hb := pow_le_pow_left₀ (abs_nonneg _) (pilot_bias_near hh hr) 2
  rw [sq_abs] at hb
  linarith only [hv,htop,hb]

theorem pilot_interpolate (hp : PilotBand n ε) (hh : BandShape h)
    (i j : ℕ) {A B : ℝ}
    (ha : (∫ y, |pilotZ n ε y-1|^(i*2) ∂goodLaw n ε h) ≤ A)
    (hb : (∫ y, |pilotZ n ε y-1|^(j*2) ∂goodLaw n ε h) ≤ B) :
    (∫ y, |pilotZ n ε y-1|^(i+j) ∂goodLaw n ε h) ≤ √(A*B) := by
  let f := fun y => |pilotZ n ε y-1|
  have hm : Measurable f := continuous_abs.measurable.comp ((pilotZ_meas _ _).sub_const _)
  have hi (k : ℕ) : MemLp (fun y => f y^k) 2 (goodLaw n ε h) := by
    apply (memLp_two_iff_integrable_sq (hm.pow_const k).aestronglyMeasurable).mpr
    simp_rw [← pow_mul]
    exact (pilot_abs_int hp hh 1 (k*2)).integrableOn
  have hx := integral_cauchy (hi i) (hi j)
  simp only [f,← pow_mul,← pow_add] at hx
  apply ((le_abs_self _).trans hx).trans
  rw [← Real.sqrt_mul (integral_nonneg (fun _ => pow_nonneg (abs_nonneg _) _))]
  have hn : 0 ≤ A := (integral_nonneg (fun _ => pow_nonneg (abs_nonneg _) _)).trans ha
  exact Real.sqrt_le_sqrt (mul_le_mul ha hb
    (integral_nonneg (fun _ => pow_nonneg (abs_nonneg _) _)) hn)

theorem pilot_m3 (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    (∫ y, |pilotZ n ε y-1|^3 ∂goodLaw n ε h) ≤ 0.011 := by
  refine (pilot_interpolate hp hh 1 2 (pilot_m2 hp hh hr) (pilot_m4 hp hh hr)).trans ?_
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩

theorem pilot_m5 (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    (∫ y, |pilotZ n ε y-1|^5 ∂goodLaw n ε h) ≤ 0.0024 := by
  refine (pilot_interpolate hp hh 2 3 (pilot_m4 hp hh hr) (pilot_m6 hp hh hr)).trans ?_
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩

theorem pilot_good_range (hh : BandShape h) (hr : 0.97 ≤ shapeBias h)
    {y : Fin n → ℝ} (hy : y ∈ pilotGood n ε h) : |pilotZ n ε y-1| ≤ 1.63 := by
  exact (abs_sub_le _ (shapeBias h) _).trans
    ((add_le_add (show |pilotZ n ε y-shapeBias h| ≤ 1.6 from hy)
      (pilot_bias_near hh hr)).trans (by norm_num))

end
end V8.RealModel
