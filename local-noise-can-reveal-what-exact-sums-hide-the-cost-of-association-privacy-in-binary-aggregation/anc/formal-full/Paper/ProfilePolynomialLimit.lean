import Paper.PolynomialGrowthLimit

set_option autoImplicit false

namespace Paper

open MeasureTheory Set Filter Topology
open scoped BigOperators

noncomputable def powerCoeffEval {d : ℕ} (a : Fin (d+1) → ℝ) (x : ℝ) : ℝ :=
  ∑ j, a j*x^j.val

noncomputable def scalarSupportProfile (R b u : ℝ) : ℝ :=
  u-b+(R-1)*max (u-b) 0

theorem scalarSupportProfile_abs_sub_le {R : ℝ} (hR : 1 ≤ R) (b x y : ℝ) :
    |scalarSupportProfile R b x-scalarSupportProfile R b y| ≤ R*|x-y| := by
  unfold scalarSupportProfile
  by_cases h : y ≤ x
  · have hmono : max (y-b) 0 ≤ max (x-b) 0 := max_le_max (by linarith) le_rfl
    have hdist : max (x-b) 0-max (y-b) 0 ≤ x-y := by
      obtain hx|hx := le_total 0 (x-b)
      · rw [max_eq_left hx]
        linarith [le_max_left (y-b) 0]
      · rw [max_eq_right hx]
        linarith [le_max_right (y-b) 0]
    have h₁ := mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hR)
    have h₂ := mul_le_mul_of_nonneg_left hdist (sub_nonneg.mpr hR)
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (by linarith)]
    nlinarith
  · have hxy : x ≤ y := le_of_not_ge h
    have hmono : max (x-b) 0 ≤ max (y-b) 0 := max_le_max (by linarith) le_rfl
    have hdist : max (y-b) 0-max (x-b) 0 ≤ y-x := by
      obtain hy|hy := le_total 0 (y-b)
      · rw [max_eq_left hy]
        linarith [le_max_left (x-b) 0]
      · rw [max_eq_right hy]
        linarith [le_max_right (x-b) 0]
    have h₁ := mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hR)
    have h₂ := mul_le_mul_of_nonneg_left hdist (sub_nonneg.mpr hR)
    rw [abs_of_nonpos (sub_nonpos.mpr hxy),abs_of_nonpos (by linarith)]
    nlinarith

theorem powerCoeffEval_abs_le {d : ℕ} (a : Fin (d+1) → ℝ) (x : ℝ) :
    |powerCoeffEval a x| ≤ (∑ j, |a j|)*(1+|x|^d) := by
  unfold powerCoeffEval
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left (abs_pow_le_one_add_abs_pow x (by omega)) (abs_nonneg _)

theorem continuous_scalarSupportProfile_eval {d : ℕ} (a : Fin (d+1) → ℝ) (R b : ℝ) :
    Continuous (fun x => scalarSupportProfile R b (powerCoeffEval a x)) := by
  unfold scalarSupportProfile powerCoeffEval
  fun_prop

theorem scalarSupportProfile_eval_growth {d : ℕ} (a : Fin (d+1) → ℝ) {R : ℝ}
    (hR : 1 ≤ R) (b x : ℝ) :
    |scalarSupportProfile R b (powerCoeffEval a x)| ≤
      (R*((∑ j, |a j|)+|b|))*(1+|x|^d) := by
  have hz : scalarSupportProfile R b b = 0 := by simp [scalarSupportProfile]
  have hl := scalarSupportProfile_abs_sub_le hR b (powerCoeffEval a x) b
  rw [hz,sub_zero] at hl
  rw [mul_assoc]
  refine hl.trans (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (zero_le_one.trans hR))
  have ha := powerCoeffEval_abs_le a x
  have hb := le_mul_of_one_le_right (abs_nonneg b)
    (le_add_of_nonneg_right (pow_nonneg (abs_nonneg x) d))
  nlinarith

private theorem powerCoeffEval_sub {d : ℕ} (a b : Fin (d+1) → ℝ) (x : ℝ) :
    powerCoeffEval a x-powerCoeffEval b x = powerCoeffEval (a-b) x := by
  unfold powerCoeffEval
  simp only [← Finset.sum_sub_distrib,Pi.sub_apply,sub_mul]

private theorem scalarSupportProfile_eval_integrable {d : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {R : ℝ} (hR : 1 ≤ R) (a : Fin (d+1) → ℝ) (b : ℝ)
    (hint : Integrable (fun x : ℝ => |x|^(d+1)) μ) :
    Integrable (fun x => scalarSupportProfile R b (powerCoeffEval a x)) μ := by
  refine integrable_of_polynomial_growth (continuous_scalarSupportProfile_eval a R b) ?_
    d (scalarSupportProfile_eval_growth a hR b) hint
  exact mul_nonneg (zero_le_one.trans hR) (add_nonneg
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _))

/-- The polynomial and its positive part may both vary through the finite
coefficient vector without losing convergence of the weighted support integral. -/
theorem tendsto_integral_scalarSupportProfile_of_coeff {ι : Type*} {u : Filter ι}
    {μ : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} (hμ : Tendsto μ u (𝓝 ν))
    {d : ℕ} {a : ι → Fin (d+1) → ℝ} {a₀ : Fin (d+1) → ℝ}
    (ha : ∀ j, Tendsto (fun i => a i j) u (𝓝 (a₀ j)))
    {R B : ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B) (b : ℝ)
    (hint : ∀ i, Integrable (fun x : ℝ => |x|^(d+1)) (μ i))
    (hint' : Integrable (fun x : ℝ => |x|^(d+1)) ν)
    (hμB : ∀ i, (∫ x : ℝ, |x|^(d+1) ∂(μ i : Measure ℝ)) ≤ B)
    (hνB : (∫ x : ℝ, |x|^(d+1) ∂(ν : Measure ℝ)) ≤ B) :
    Tendsto (fun i => ∫ x, scalarSupportProfile R b (powerCoeffEval (a i) x) ∂(μ i : Measure ℝ)) u
      (𝓝 (∫ x, scalarSupportProfile R b (powerCoeffEval a₀ x) ∂(ν : Measure ℝ))) := by
  let G (v : Fin (d+1) → ℝ) x := scalarSupportProfile R b (powerCoeffEval v x)
  let err (i : ι) := ∑ j, |a i j-a₀ j|
  have hR₀ := zero_le_one.trans hR
  have hfix := tendsto_integral_of_polynomial_growth hμ (continuous_scalarSupportProfile_eval a₀ R b)
    (mul_nonneg hR₀ (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _))) hB d
    (scalarSupportProfile_eval_growth a₀ hR b) hint hint' hμB hνB
  have haerr : Tendsto err u (𝓝 0) := by
    have hf (j : Fin (d+1)) : Tendsto (fun i => |a i j-a₀ j|) u (𝓝 0) := by
      simpa only [sub_self,abs_zero] using ((ha j).sub (tendsto_const_nhds (x := a₀ j))).abs
    have ht (s : Finset (Fin (d+1))) : Tendsto (fun i => ∑ j ∈ s, |a i j-a₀ j|) u (𝓝 0) := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using
          (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ)) u (𝓝 0))
      | insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        simpa only [add_zero] using (hf j).add ih
    exact ht Finset.univ
  have herr : Tendsto (fun i => (R*(2+B))*err i) u (𝓝 0) := by
    simpa only [mul_zero] using haerr.const_mul (R*(2+B))
  have hdiff : Tendsto (fun i => (∫ x, G (a i) x ∂(μ i : Measure ℝ)) -
      (∫ x, G a₀ x ∂(μ i : Measure ℝ))) u (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) herr
    have hI := scalarSupportProfile_eval_integrable hR (a i) b (hint i)
    have hI₀ := scalarSupportProfile_eval_integrable hR a₀ b (hint i)
    have hPd : Integrable (fun x : ℝ => |x|^d) (μ i) := (Integrable.mono'
      ((integrable_const (1 : ℝ)).add (hint i)) (by fun_prop)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg x) _)]
        exact abs_pow_le_one_add_abs_pow x (Nat.le_succ _)))
    have hpd : (∫ x : ℝ, |x|^d ∂(μ i : Measure ℝ)) ≤ 1+B := by
      refine (integral_mono hPd ((integrable_const (1 : ℝ)).add (hint i))
        (fun x => abs_pow_le_one_add_abs_pow x (Nat.le_succ _))).trans ?_
      change (∫ x : ℝ, (1 : ℝ)+|x|^(d+1) ∂(μ i : Measure ℝ)) ≤ _
      rw [integral_add (integrable_const _) (hint i)]
      simpa using add_le_add_right (hμB i) (1 : ℝ)
    have hpt (x : ℝ) : ‖G (a i) x-G a₀ x‖ ≤ (R*err i)*(1+|x|^d) := by
      rw [Real.norm_eq_abs]
      have hb' := scalarSupportProfile_abs_sub_le hR b (powerCoeffEval (a i) x) (powerCoeffEval a₀ x)
      refine hb'.trans ?_
      rw [powerCoeffEval_sub, mul_assoc]
      exact mul_le_mul_of_nonneg_left (powerCoeffEval_abs_le (a i-a₀) x) hR₀
    change ‖(∫ x, G (a i) x ∂(μ i : Measure ℝ)) - (∫ x, G a₀ x ∂(μ i : Measure ℝ))‖ ≤ _
    rw [← integral_sub hI hI₀]
    calc
      _ ≤ ∫ x, ‖G (a i) x-G a₀ x‖ ∂(μ i : Measure ℝ) := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (R*err i)*(1+|x|^d) ∂(μ i : Measure ℝ) :=
        integral_mono (hI.sub hI₀).norm (((integrable_const 1).add hPd).const_mul _) hpt
      _ ≤ _ := by
        have hconst : (∫ _ : ℝ, (1 : ℝ) ∂(μ i : Measure ℝ)) = 1 := by simp
        rw [integral_const_mul, integral_add (integrable_const _) hPd,hconst]
        have hE : 0 ≤ err i := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        have hkt := mul_le_mul_of_nonneg_left (add_le_add_right hpd (1 : ℝ)) (mul_nonneg hR₀ hE)
        nlinarith
  have h := hdiff.add hfix
  simpa only [G,zero_add,sub_add_cancel] using h

end Paper

