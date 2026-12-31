import V8Math.PilotSecond
import V8Math.ScoreEnergy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def pilotGood (n : ℕ) (ε : ℝ) (h : ℝ → ℝ) :=
  {y | |pilotZ n ε y-shapeBias h| ≤ 1.6}

abbrev goodLaw (n : ℕ) (ε : ℝ) (h : ℝ → ℝ) :=
  (pilotLaw n ε h).restrict (pilotGood n ε h)

variable {n : ℕ} {ε : ℝ} {h : ℝ → ℝ}

theorem pilotGood_meas (n : ℕ) (ε : ℝ) (h : ℝ → ℝ) : MeasurableSet (pilotGood n ε h) :=
  measurableSet_le (continuous_abs.measurable.comp ((pilotZ_meas n ε).sub_const _)) measurable_const

theorem pilot_exp_numeric : 2*Real.exp (-79.8) < 4.5/10^35 := by
  have h1 : (2.71828:ℝ)^79 ≤ Real.exp 79 := by
    calc
      _ ≤ (Real.exp 1)^79 := pow_le_pow_left₀ (by norm_num)
        (by linarith only [Real.exp_one_gt_d9]) _
      _ = _ := by rw [← Real.exp_natCast_mul];norm_num
  have h2 : (1.01:ℝ)^80 ≤ Real.exp 0.8 := by
    calc
      _ ≤ (Real.exp 0.01)^80 := pow_le_pow_left₀ (by norm_num)
        (by linarith only [Real.add_one_le_exp 0.01]) _
      _ = _ := by rw [← Real.exp_natCast_mul];norm_num
  have h := mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
  rw [← Real.exp_add,show (79:ℝ)+0.8=79.8 by norm_num] at h
  rw [Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4.5/10^35))

theorem pilotGood_tail (hp : PilotBand n ε) (hh : BandShape h) :
    (pilotLaw n ε h).real (pilotGood n ε h)ᶜ < 4.5/10^35 := by
  let _ := hh.prob hp.unit
  have hs : (pilotGood n ε h)ᶜ ⊆ {y | 1.6 ≤ |pilotZ n ε y-shapeBias h|} :=
    fun y hy => le_of_lt (lt_of_not_ge (show ¬ |pilotZ n ε y-shapeBias h| ≤ 1.6 from hy))
  apply lt_of_le_of_lt ((measureReal_mono hs).trans
    (pilotZ_tail hp hh (by norm_num : (0:ℝ) ≤ 1.6))) _
  apply lt_of_le_of_lt _ pilot_exp_numeric
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  rw [div_le_iff₀ (mul_pos (by norm_num) hp.var_pos)]
  linarith only [hp.var_bound]

theorem pilotGood_risk (hp : PilotBand n ε) (hh : BandShape h) :
    4*(pilotLaw n ε h).real (pilotGood n ε h)ᶜ < 0.001*capSquare ε*ε^4 := by
  have hu := mul_le_mul biasUnit_bounds.1 (pow_le_pow_left₀ (by norm_num) hp.lo 6)
    (by norm_num) (sq_nonneg capBiasUnit)
  unfold capSquare
  linarith only [hu,pilotGood_tail hp hh]

theorem integral_cauchy {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |∫ x, f x*g x ∂P| ≤ √(∫ x, f x^2 ∂P) * √(∫ x, g x^2 ∂P) := by
  have he : (∫ x, f x*g x ∂P) = inner ℝ (hg.toLp g) (hf.toLp f) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
    simp only [RCLike.inner_apply,conj_trivial,hx,hy]
  rw [he,realLp_square hf,realLp_square hg,Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _),mul_comm]
  exact abs_real_inner_le_norm _ _

theorem pilot_restricted_norm (hp : PilotBand n ε) (hh : BandShape h) (s : Set (Fin n → ℝ)) :
    √(∫ y in s, pilotZ n ε y^2 ∂pilotLaw n ε h) < 1.009 := by
  exact lt_of_le_of_lt (Real.sqrt_le_sqrt (setIntegral_le_integral
    (pilotZ_lp hp hh).integrable_sq (ae_of_all _ fun _ => sq_nonneg _))) (pilotZ_norm hp hh)

theorem pilotGood_mean_error (hp : PilotBand n ε) (hh : BandShape h) :
    |(∫ y, pilotZ n ε y ∂goodLaw n ε h) - shapeBias h| < 1/10^17 := by
  let _ := hh.prob hp.unit
  have hc := integral_cauchy ((pilotZ_lp hp hh).restrict (pilotGood n ε h)ᶜ)
    (memLp_const (1:ℝ))
  simp only [mul_one,one_pow,setIntegral_const,smul_eq_mul] at hc
  have he := integral_add_compl (pilotGood_meas n ε h) ((pilotZ_lp hp hh).integrable (by norm_num))
  rw [pilotZ_mean hp hh] at he
  have hs : √((pilotLaw n ε h).real (pilotGood n ε h)ᶜ) < 7/10^18 :=
    (Real.sqrt_lt' (by norm_num)).mpr ((pilotGood_tail hp hh).trans (by norm_num))
  have ht := mul_le_mul (pilot_restricted_norm hp hh (pilotGood n ε h)ᶜ).le hs.le
    (Real.sqrt_nonneg _) (by norm_num)
  unfold goodLaw
  rw [← he,sub_add_cancel_left,abs_neg]
  exact lt_of_le_of_lt (hc.trans ht) (by norm_num)

end
end V8.RealModel
