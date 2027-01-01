import LocalCertificate
import CountPosterior
open MeasureTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 1800000
variable {ι Ξ Ω : Type*} [Fintype ι] [MeasurableSpace Ξ] [MeasurableSpace Ω]

/-- x contains the entire input experiment, including the roster. Only
    the signed weight is required to ignore protocol coins. The decoder
    may use all coordinates. The bias is outside the inner expectation. -/
theorem signed_bias (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (T : Ξ → ι → ℝ) (e : Ξ × Ω → ι → ℝ)
    {b ε : ℝ} (hb : 0 ≤ b) (hd : 0 < (Fintype.card ι:ℝ))
    (cap : ∀ x i, |T x i| ≤ b)
    (bias : ∀ x, (∑ i, |∫ ω, e (x,ω) i ∂ρ|) ≤ ε*Fintype.card ι)
    (hi : ∀ i, Integrable (fun z => T z.1 i * e z i) (μ.prod ρ)) :
    |(∫ z, ∑ i, T z.1 i * e z i ∂μ.prod ρ) / (Fintype.card ι:ℝ)| ≤ b*ε := by
  let H := fun z => ∑ i, T z.1 i * e z i
  have ih : Integrable H (μ.prod ρ) := integrable_finsetSum _ (fun i _ => hi i)
  rw [integral_prod _ ih,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  apply abs_integral_le_integral_abs.trans
  have h : ∀ᵐ x ∂μ, |∫ ω, H (x,ω) ∂ρ| ≤ b*ε*Fintype.card ι := by
    filter_upwards [ae_all_iff.mpr (fun i => (hi i).prod_right_ae)] with x hx
    unfold H
    rw [integral_finsetSum _ (fun i _ => hx i)]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b:=∑ i, b * |∫ ω, e (x,ω) i ∂ρ|)
    · apply sum_le_sum
      intro i _
      rw [integral_const_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right (cap x i) (abs_nonneg _)
    · rw [← mul_sum,mul_assoc]
      exact mul_le_mul_of_nonneg_left (bias x) hb
  have h1 := integral_mono_ae ih.integral_prod_left.abs (integrable_const _) h
  simpa using h1

/-- The five conditional bounds are for s times the realized pairwise
    spread. Both full-range labels can cost k, each with weight 1/k. -/
theorem spread_mixture {k u t p e r : ℝ} (hk : 0 < k)
    (hu : u ≤ k) (ht : t ≤ k) (hp : p ≤ 1) (he : e ≤ 2) (hr : r ≤ 1) :
    (u/k + t/k + p/4 + e/4)/2 + r/2 ≤ 4 := by
  have h1 : u/k ≤ 1 := by rwa [div_le_iff₀ hk,one_mul]
  have h2 : t/k ≤ 1 := by rwa [div_le_iff₀ hk,one_mul]
  linarith

theorem endpoint_spread {k : ℝ} (hk : 0 < k) (p : ℝ)
    (hp : p = 1/k ∨ p = 1-1/k) : 2*k*p*(1-p) ≤ 2 := by
  rcases hp with rfl|rfl <;> field_simp <;> linarith

theorem local_risk (μ : Measure Ω) [IsProbabilityMeasure μ] (D e y : Ω → ℝ)
    {C K : ℝ} (hc : 0 ≤ C)
    (risk : (∫ x, e x^2 ∂μ) ≤ C*(1+∫ x, D x ∂μ))
    (spread : (∫ x, D x ∂μ) ≤ 4)
    (cap : ∀ x, |y x| ≤ K)
    (hi : Integrable (fun x => e x^2) μ)
    (ho : Measurable (fun x => y x + e x)) :
    Energy μ e (5*C) ∧ Energy μ (fun x => y x+e x) (2*(5*C)+2*K^2) := by
  have hr : (∫ x, e x^2 ∂μ) ≤ 5*C := by nlinarith
  have hb (x : Ω) : (y x+e x)^2 ≤ 2*e x^2+2*K^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (cap x) 2
    rw [sq_abs] at h
    nlinarith [sq_nonneg (y x-e x)]
  have hu : Integrable (fun x => 2*e x^2 + 2*K^2) μ :=
    (hi.const_mul _).add (integrable_const _)
  have hO : Integrable (fun x => (y x+e x)^2) μ := by
    apply hu.mono' (ho.pow_const 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ))]
    exact hb x
  refine ⟨⟨hi,hr⟩,hO,(integral_mono hO hu hb).trans ?_⟩
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul]
  simp
  linarith

theorem reference_risk (ρ σ : Measure Ω) (e : Ω → ℝ)
    (hi : Integrable (fun x => e x^2) ρ) (hj : Integrable (fun x => e x^2) σ)
    {R : ℝ} (h : (∫ x, e x^2 ∂(ENNReal.ofReal (1/2) • (ρ+σ))) ≤ R) :
    (∫ x, e x^2 ∂ρ) ≤ 2*R := by
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul,
    integral_add_measure hi hj] at h
  linarith [integral_nonneg (μ:=σ) (fun x => sq_nonneg (e x))]

end Dropout

#print axioms Dropout.signed_bias
#print axioms Dropout.spread_mixture
#print axioms Dropout.endpoint_spread
#print axioms Dropout.local_risk
#print axioms Dropout.reference_risk
