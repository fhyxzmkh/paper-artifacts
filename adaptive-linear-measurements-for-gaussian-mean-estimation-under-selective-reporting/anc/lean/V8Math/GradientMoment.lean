import V8Math.ScoreGradient

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {B : κ → Option ι → ℝ}

omit [Fintype ι] in
theorem rowEnergy_nonneg {G : (κ → ℝ) → κ → ℝ} (x : κ → ℝ) :
    0 ≤ rowEnergy G x := Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype ι] in
theorem rowEnergy_cont {G : (κ → ℝ) → κ → ℝ} (hc : Continuous G) :
    Continuous (rowEnergy G) := by unfold rowEnergy;fun_prop

theorem scoreGradient_lp (ho : OrthoRows B) (hl : ∀ i, leverage B (some i) ≤ 1/2) :
    MemLp (rowEnergy (scoreGradient B)) 2 (gaussianRows κ) := by
  apply ((dropSum_lp hl).const_mul (capBiasUnit^2)).mono
    (rowEnergy_cont (scoreGradient_cont B)).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_of_nonneg (rowEnergy_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (dropSum_nonneg _ _))]
  exact scoreGradient_pointwise ho x

theorem scoreGradient_moment (ho : OrthoRows B)
    (hl : ∀ i, leverage B (some i) ≤ 1/2) (hr : reportTrace B ≤ 19) :
    (∫ x, rowEnergy (scoreGradient B) x ^ 2 ∂gaussianRows κ) ≤
      (capBiasUnit^2)^2*((19*0.62/2)^2+19*0.62) := by
  have h := integral_mono (scoreGradient_lp ho hl).integrable_sq
    ((dropSum_lp hl).const_mul (capBiasUnit^2)).integrable_sq
    (fun x => pow_le_pow_left₀ (rowEnergy_nonneg x) (scoreGradient_pointwise ho x) 2)
  simp_rw [mul_pow,integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (dropSum_second ho hl hr) (sq_nonneg _))

theorem scoreGradient_bound (ho : OrthoRows B)
    (hl : ∀ i, leverage B (some i) ≤ 1/2) (hr : reportTrace B ≤ 19) :
    √(∫ x, rowEnergy (scoreGradient B) x ^ 2 ∂gaussianRows κ) < 4.35 := by
  have h := scoreGradient_moment ho hl hr
  have hb := pow_le_pow_left₀ (sq_nonneg _) biasUnit_bounds.2.1 2
  apply Real.sqrt_lt' (by norm_num : (0:ℝ) < 4.35) |>.mpr
  linarith only [h,hb]

theorem projectedSum_cont (B : κ → Option ι → ℝ) : Continuous (projectedSum B) := by
  have hh : Continuous oddGaussianTail := continuous_iff_continuousAt.mpr
    fun x => (dOddGaussianTail x).continuousAt
  unfold projectedSum projectedTerm rowRead
  fun_prop

theorem projectedSum_odd (B : κ → Option ι → ℝ) (x : κ → ℝ) :
    projectedSum B (-x) = -projectedSum B x := by
  unfold projectedSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hn (v : κ → ℝ) : rowRead v (-x) = -rowRead v x := by
    simp [rowRead,Finset.sum_neg_distrib]
  rw [projectedTerm,projectedTerm,hn,neg_div,oddGaussianTail_odd]
  ring

theorem projectedSum_fourLp (ho : OrthoRows B) (hl : ∀ i, leverage B (some i) ≤ 1/2) :
    MemLp (projectedSum B) 2 (gaussianRows κ) ∧
      MemLp (fun x => projectedSum B x ^ 2) 2 (gaussianRows κ) := by
  obtain ⟨A,ha,h2,h4,_⟩ := projectedScore_exists ho
  have he := projectedScore_formula ho hl ha (h2.integrable (by norm_num))
  refine ⟨h2.ae_eq he, (memLp_two_iff_integrable_sq
    ((projectedSum_cont B).pow 2).aestronglyMeasurable).mpr ?_⟩
  apply h4.congr
  filter_upwards [he] with x hx
  change A x ^4 = (projectedSum B x ^ 2)^2
  rw [hx,← pow_mul]

end
end V8.RealModel
