import V8Math.DropColumns

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype κ] {B : κ → ι → ℝ} {i j : ι}

theorem even_pair_covariance (hi : 0 < leverage B i) (hj : 0 < leverage B j)
    (hl : leverage B i ≤ 1/2) (hk : leverage B j ≤ 1/2) :
    |∫ x, centeredDrop B i x * centeredDrop B j x ∂gaussianRows κ| ≤
      (gramEntry B i j)^2/(leverage B i*leverage B j) *
      (gNorm (dropFluctuation (leverage B i)) * gNorm (dropFluctuation (leverage B j))) := by
  have hh := normalizedColumn_cross hi hj
  have hs := unit_pair_series (normalizedColumn_unit hi) (normalizedColumn_unit hj)
    (dropFluctuation_lp hl) (dropFluctuation_lp hk)
  simp_rw [centeredDrop_read hi,centeredDrop_read hj] at hs
  have hr : |rowRead (normalizedColumn B i) (normalizedColumn B j)| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs,hh,one_pow]
    exact (div_le_one (by positivity)).mpr (gramEntry_sq_le B i j)
  rw [← hh]
  exact even_series_bound _ _ hr (dropFluctuation_centered ⟨hi.le,hl⟩) hs

theorem dropFluctuation_norm (hi : 0 < leverage B i) (hl : leverage B i ≤ 1/2) :
    gNorm (dropFluctuation (leverage B i)) ≤ √0.62*leverage B i := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.62)]
  exact dropFluctuation_second ⟨hi.le,hl⟩

theorem drop_covariance (hl : leverage B i ≤ 1/2) (hk : leverage B j ≤ 1/2) :
    |∫ x, centeredDrop B i x * centeredDrop B j x ∂gaussianRows κ| ≤
      0.62*(gramEntry B i j)^2 := by
  by_cases hi : 0 < leverage B i
  · by_cases hj : 0 < leverage B j
    · have h := mul_le_mul (dropFluctuation_norm hi hl) (dropFluctuation_norm hj hk)
        (gNorm_nonneg _) (by positivity)
      rw [mul_mul_mul_comm (√0.62),Real.mul_self_sqrt (by norm_num)] at h
      refine (even_pair_covariance hi hj hl hk).trans
        ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_)
      field_simp
    · simp only [centeredDrop_null hj,mul_zero,integral_zero,abs_zero];positivity
  · simp only [centeredDrop_null hi,zero_mul,integral_zero,abs_zero];positivity

theorem columnDrop_cross (hl : leverage B i ≤ 1/2) (hk : leverage B j ≤ 1/2) :
    (∫ x, columnDrop B i x^2 * columnDrop B j x^2 ∂gaussianRows κ) ≤
      dropMean (leverage B i)*dropMean (leverage B j)+0.62*(gramEntry B i j)^2 := by
  let a := dropMean (leverage B i)
  let b := dropMean (leverage B j)
  let f := fun x => columnDrop B i x^2
  let g := fun x => columnDrop B j x^2
  have hf : MemLp f 2 (gaussianRows κ) := columnDrop_square_lp hl
  have hg : MemLp g 2 (gaussianRows κ) := columnDrop_square_lp hk
  have h1 : Integrable (fun x => f x*g x) (gaussianRows κ) := hf.integrable_mul hg
  have h2 := (hf.integrable (by norm_num)).const_mul b
  have h3 := (hg.integrable (by norm_num)).const_mul a
  have h4 : Integrable (fun x => f x*g x-b*f x) (gaussianRows κ) := h1.sub h2
  have h5 : Integrable (fun x => f x*g x-b*f x-a*g x) (gaussianRows κ) := h4.sub h3
  have h := (le_abs_self _).trans (drop_covariance hl hk)
  have e (x) : centeredDrop B i x * centeredDrop B j x = f x*g x-b*f x-a*g x+a*b := by
    unfold centeredDrop f g a b
    ring
  simp_rw [e] at h
  rw [integral_add h5 (integrable_const _),integral_sub h4 h3,integral_sub h1 h2,
    integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul] at h
  unfold f g a b at h
  rw [columnDrop_square_mean hl,columnDrop_square_mean hk] at h
  linarith only [h]

end
end V8.RealModel
