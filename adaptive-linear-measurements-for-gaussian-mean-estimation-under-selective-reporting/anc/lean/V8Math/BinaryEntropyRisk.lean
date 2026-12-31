import V8Math.PaperMatrix

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

variable {X : Type} [MeasurableSpace X] {P Q G : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    {f : X → ℝ} {η : ℝ}

theorem kl_test_inequality (hη : 0 ≤ η) (hk : klDiv P G ≤ ENNReal.ofReal η)
    (mf : Measurable f) (bf : UniformBound f) :
    (∫ x, f x ∂P) ≤ η+(∫ x, Real.exp (f x) ∂G)-1 := by
  obtain ⟨ha,hi⟩ := klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk)
  have hp := bf.integrable (μ := P) mf
  have he := bf.exp.integrable (μ := G) mf.exp
  let _ := isProbabilityMeasure_tilted he
  have hj := integral_llr_add_sub_measure_univ_nonneg
    (ha.trans (absolutelyContinuous_tilted he)) (integrable_llr_tilted_right ha hp hi he)
  rw [probReal_univ,probReal_univ,integral_llr_tilted_right ha hp he hi] at hj
  have hc := ENNReal.toReal_mono ENNReal.ofReal_ne_top hk
  rw [ENNReal.toReal_ofReal hη,toReal_klDiv_of_measure_eq ha (by simp)] at hc
  have ht : 0 < ∫ x, Real.exp (f x) ∂G := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos (f x)).le) he]
    simp [Function.support,Real.exp_ne_zero]
  linarith [Real.log_le_sub_one_of_pos ht]

def signPay (u x : ℝ) := 1/2 - (x-u)^2/(2*u^2)

theorem signPay_meas (u : ℝ) : Measurable (signPay u) := by unfold signPay;fun_prop

omit [MeasurableSpace X] in
theorem signPay_bdd (bf : UniformBound f) (u : ℝ) : UniformBound (fun x => signPay u (f x)) :=
  (UniformBound.const (1/2)).sub ((bf.sub (UniformBound.const u)).sq.div_const _)

theorem signPay_exp {u : ℝ} (hu : u ≠ 0) (x : ℝ) :
    Real.exp (signPay u x)+Real.exp (signPay (-u) x) ≤ 2 := by
  have h₁ : signPay u x = x/u-(x/u)^2/2 := by unfold signPay;field_simp;ring
  have h₂ : signPay (-u) x = -(x/u)-(x/u)^2/2 := by unfold signPay;field_simp;ring
  rw [h₁,h₂,Real.exp_sub,Real.exp_sub,← add_div,div_le_iff₀ (Real.exp_pos _)]
  have he := Real.cosh_le_exp_half_sq (x/u)
  rw [Real.cosh_eq] at he
  linarith

theorem signPay_integral (P : Measure X) [IsProbabilityMeasure P] (mf : Measurable f)
    (bf : UniformBound f) (u : ℝ) :
    (∫ x, signPay u (f x) ∂P) = 1/2-(∫ x, (f x-u)^2 ∂P)/(2*u^2) := by
  have hi : Integrable (fun x => (f x-u)^2/(2*u^2)) P :=
    (((bf.sub (UniformBound.const u)).sq).integrable ((mf.sub_const u).pow_const 2)).div_const _
  unfold signPay
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,integral_div]

/-- Exponential tests prove the binary Bayes bound directly, including for
    a randomized decision rule with the randomization included in the observation. -/
theorem binary_KL_risk (hη : 0 ≤ η) (hp : klDiv P G ≤ ENNReal.ofReal η)
    (hq : klDiv Q G ≤ ENNReal.ofReal η) (mf : Measurable f) (bf : UniformBound f) (u : ℝ) :
    u^2*(1-2*η) ≤
      ((∫ x, (f x-u)^2 ∂P)+(∫ x, (f x-(-u))^2 ∂Q))/2 := by
  by_cases hu : u = 0
  · subst u
    simp only [zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact div_nonneg (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _)) (by norm_num)
  have m (a : ℝ) : Measurable (fun x => signPay a (f x)) := (signPay_meas a).comp mf
  have hi (a : ℝ) : Integrable (fun x => Real.exp (signPay a (f x))) G :=
    (signPay_bdd bf a).exp.integrable (m a).exp
  have h := kl_test_inequality hη hp (m u) (signPay_bdd bf u)
  have k := kl_test_inequality hη hq (m (-u)) (signPay_bdd bf (-u))
  rw [signPay_integral P mf bf] at h
  rw [signPay_integral Q mf bf,neg_sq] at k
  have he : (∫ x, Real.exp (signPay u (f x))+Real.exp (signPay (-u) (f x)) ∂G) ≤ 2 := by
    refine (integral_mono ((hi u).add (hi (-u))) (integrable_const 2)
      (fun x => signPay_exp hu (f x))).trans_eq ?_
    simp
  rw [integral_add (hi u) (hi (-u))] at he
  have hh : 1-2*η ≤ ((∫ x, (f x-u)^2 ∂P)+(∫ x, (f x-(-u))^2 ∂Q))/(2*u^2) := by
    rw [add_div]
    linarith
  rw [le_div_iff₀ (by positivity)] at hh
  linarith

end
end V8.RealModel
