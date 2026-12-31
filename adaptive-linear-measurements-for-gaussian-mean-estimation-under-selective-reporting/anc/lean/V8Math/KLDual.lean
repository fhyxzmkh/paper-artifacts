import V8Math.EntropyWeight

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory
open scoped Topology

def klProbe (n : ℕ) (x : ℝ) :=
  if x=0 then -(n:ℝ) else if |Real.log x| ≤ n then Real.log x else 0
def klReward (n : ℕ) (x : ℝ) := x*klProbe n x + 1 - Real.exp (klProbe n x)

theorem klProbe_meas (n : ℕ) : Measurable (klProbe n) := by
  unfold klProbe
  exact Measurable.ite (measurableSet_eq_fun measurable_id' measurable_const) measurable_const
    (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp Real.measurable_log)
      measurable_const) Real.measurable_log measurable_const)

theorem klProbe_bdd (n : ℕ) : UniformBound (klProbe n) := by
  refine ⟨n,by positivity,fun x => ?_⟩
  unfold klProbe
  split
  · simp
  · split
    · assumption
    · simp

theorem klReward_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ klReward n x := by
  unfold klReward
  rcases hx.eq_or_lt with he|hp
  · subst x
    simp only [klProbe,ite_true,zero_mul,zero_add]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by simp))
  · by_cases h : |Real.log x| ≤ n
    · simp only [klProbe,ite_eq_right hp.ne',ite_eq_left h,Real.exp_log hp]
      exact klFun_nonneg hx
    · simp [klProbe,h,hp.ne']

theorem klReward_tendsto {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => klReward n x) atTop (𝓝 (klFun x)) := by
  rcases hx.eq_or_lt with he|hp
  · subst x
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simp only [klFun_zero,klReward,klProbe,ite_true,zero_mul,zero_add]
    simpa only [Function.comp_def,sub_zero] using! hh.const_sub 1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |Real.log x|)]
      with n hn
    simp only [klReward,klProbe,ite_eq_right hp.ne',ite_eq_left hn,Real.exp_log hp,klFun]

variable {X : Type} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {C : ℝ}

theorem klReward_integral (ha : P ≪ Q)
    (h : ∀ z : X → ℝ, Measurable z → UniformBound z →
      (∫ x, z x ∂P) ≤ C + (∫ x, Real.exp (z x) ∂Q)-1) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (klReward n (P.rnDeriv Q x).toReal) ∂Q) ≤ ENNReal.ofReal C := by
  let f := fun x => (P.rnDeriv Q x).toReal
  let z := klProbe n ∘ f
  have mz : Measurable z := (klProbe_meas n).comp (P.measurable_rnDeriv Q).ennreal_toReal
  have bz : UniformBound z := (klProbe_bdd n).comp _
  have hi : Integrable (fun x => f x*z x) Q := bz.mul_integrable mz Measure.integrable_toReal_rnDeriv
  have hj : Integrable (fun x => f x*z x+1) Q := hi.add (integrable_const _)
  have he := bz.exp.integrable (μ := Q) mz.exp
  have hk : Integrable (fun x => klReward n (f x)) Q := hj.sub he
  rw [← ofReal_integral_eq_lintegral_ofReal hk (ae_of_all _ fun _ =>
    klReward_nonneg n ENNReal.toReal_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  change (∫ x, f x*z x+1-Real.exp (z x) ∂Q) ≤ _
  rw [integral_sub hj he,integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]
  have hx : (∫ x, f x*z x ∂Q) = ∫ x, z x ∂P := integral_rnDeriv_smul ha (f := z)
  linarith only [hx,h z mz bz]

theorem kl_le_of_bounded_tests (ha : P ≪ Q)
    (h : ∀ z : X → ℝ, Measurable z → UniformBound z →
      (∫ x, z x ∂P) ≤ C + (∫ x, Real.exp (z x) ∂Q)-1) : klDiv P Q ≤ ENNReal.ofReal C := by
  let f := fun n x => ENNReal.ofReal (klReward n (P.rnDeriv Q x).toReal)
  have mf (n) : Measurable (f n) := by
    have hm := klProbe_meas n
    unfold f klReward
    fun_prop
  have he (x) : liminf (fun n => f n x) atTop =
      ENNReal.ofReal (klFun (P.rnDeriv Q x).toReal) :=
    (ENNReal.tendsto_ofReal (klReward_tendsto ENNReal.toReal_nonneg)).liminf_eq
  rw [klDiv_eq_lintegral_klFun_of_ac ha]
  simp_rw [← he]
  exact (lintegral_liminf_le (u := atTop) mf).trans
    (liminf_le_of_frequently_le (Eventually.of_forall (klReward_integral ha h)).frequently)

end
end V8.RealModel
