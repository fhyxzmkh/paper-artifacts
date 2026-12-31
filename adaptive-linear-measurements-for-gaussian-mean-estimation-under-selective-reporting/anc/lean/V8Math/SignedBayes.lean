import V8Math.ProjectedDensity
import V8Math.PilotGood

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

theorem signed_bayes_point {M F δ u : ℝ} (hM : 0 ≤ M) (hF : |F| ≤ M) :
    u^2*M ≤ ((δ-u)^2*(M+F)+(δ+u)^2*(M-F))/2 +
      (u^2/(√2-1))*(√(M^2+F^2)-M) := by
  have hd : 0 < √(2:ℝ)-1 := by
    have h : (1:ℝ) < √(2:ℝ) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  let R := √(M^2+F^2)
  have hR : R^2 = M^2+F^2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ R := Real.sqrt_nonneg _
  have hr1 : M ≤ R := (sq_le_sq₀ hM hr0).mp (by linarith [sq_nonneg F])
  have hsq : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2 : R ≤ √2*M := by
    apply (sq_le_sq₀ hr0 (by positivity)).mp
    rw [hR,mul_pow,hsq]
    have he := (sq_le_sq₀ (abs_nonneg F) hM).mpr hF
    rw [sq_abs] at he
    linarith
  have hm : (√2-1)*(R+M) ≤ M := by
    nlinarith only [mul_le_mul_of_nonneg_left hr2 hd.le, mul_nonneg hM (sq_nonneg (√(2:ℝ))),
      congrArg (fun t : ℝ => M*t) hsq]
  have hf : (√2-1)*F^2 ≤ M*(R-M) := by
    have h := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hr1)
    nlinarith only [h,congrArg (fun q : ℝ => (√2-1)*q) hR]
  rcases hM.eq_or_lt with he|he
  · have hf0 := abs_nonpos_iff.mp (hF.trans_eq he.symm)
    simp [← he,hf0]
  have hs : M*(2*δ*u*F-M*δ^2) ≤ u^2*F^2 := by
    nlinarith only [sq_nonneg (M*δ-u*F)]
  have h := (mul_le_mul_of_nonneg_left hs hd.le).trans
    (by
      have ht := mul_le_mul_of_nonneg_left hf (sq_nonneg u)
      linarith only [ht] : (√2-1)*(u^2*F^2) ≤ M*(u^2*(R-M)))
  have hl := le_of_mul_le_mul_left (show M*((√2-1)*(2*δ*u*F-M*δ^2)) ≤
      M*(u^2*(R-M)) by linarith only [h]) he
  have h' := (le_div_iff₀ hd).mpr (show (2*δ*u*F-M*δ^2)*(√2-1) ≤ u^2*(R-M) by
    linarith only [hl])
  change u^2*M ≤ ((δ-u)^2*(M+F)+(δ+u)^2*(M-F))/2 + (u^2/(√2-1))*(R-M)
  rw [div_mul_eq_mul_div]
  linarith only [h']

/-- Squared-error risk for an equal prior on two locations from their likelihood second moments. -/
theorem signed_bayes_integral {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L₁ L₂ δ : Ω → ℝ} {u A : ℝ}
    (m₁ : Measurable L₁) (m₂ : Measurable L₂)
    (h₁ : ∀ z, 0 ≤ L₁ z) (h₂ : ∀ z, 0 ≤ L₂ z)
    (i₁ : MemLp L₁ 2 P) (i₂ : MemLp L₂ 2 P)
    (e₁ : ∫ z, L₁ z ∂P = 1) (e₂ : ∫ z, L₂ z ∂P = 1)
    (b₁ : ∫ z, L₁ z^2 ∂P ≤ A) (b₂ : ∫ z, L₂ z^2 ∂P ≤ A)
    (d₁ : Integrable (fun z => (δ z-u)^2*L₁ z) P)
    (d₂ : Integrable (fun z => (δ z+u)^2*L₂ z) P) :
    u^2*(1-(√A-1)/(√2-1)) ≤
      ((∫ z, (δ z-u)^2*L₁ z ∂P)+(∫ z, (δ z+u)^2*L₂ z ∂P))/2 := by
  let M := commonHalf L₁ L₂
  let F := signedHalf L₁ L₂
  let R := fun z => √(M z^2+F z^2)
  have hm : ∫ z, M z ∂P = 1 := by
    simp [M,commonHalf,integral_div,integral_add (i₁.integrable (by norm_num))
      (i₂.integrable (by norm_num)),e₁,e₂]
  have hr (z) : R z^2 = (L₁ z^2+L₂ z^2)/2 := by
    unfold R
    rw [Real.sq_sqrt (by positivity)]
    unfold M F commonHalf signedHalf
    ring
  have hR : MemLp R 2 P := by
    have mr : Measurable R := Real.continuous_sqrt.measurable.comp
      ((((m₁.add m₂).div_const 2).pow_const 2).add (((m₁.sub m₂).div_const 2).pow_const 2))
    apply (memLp_two_iff_integrable_sq mr.aestronglyMeasurable).mpr
    simp_rw [hr]
    exact (i₁.integrable_sq.add i₂.integrable_sq).div_const 2
  have hR2 : ∫ z, R z^2 ∂P ≤ A := by
    simp_rw [hr]
    rw [integral_div,integral_add i₁.integrable_sq i₂.integrable_sq]
    linarith only [b₁,b₂]
  have hc := integral_cauchy hR (memLp_const (1:ℝ))
  simp only [mul_one,one_pow,integral_const,probReal_univ,one_smul,Real.sqrt_one] at hc
  have hbound := (le_abs_self (∫ z, R z ∂P)).trans (hc.trans (Real.sqrt_le_sqrt hR2))
  obtain ⟨iM,_⟩ := half_memLp i₁ i₂
  have id : Integrable (fun z => ((δ z-u)^2*L₁ z+(δ z+u)^2*L₂ z)/2) P :=
    (d₁.add d₂).div_const 2
  have hdelta := (hR.integrable (by norm_num)).sub (iM.integrable (by norm_num))
  have hp (z) : u^2*M z ≤ ((δ z-u)^2*L₁ z+(δ z+u)^2*L₂ z)/2 +
      (u^2/(√2-1))*(R z-M z) := by
    have hh := signed_bayes_point (δ := δ z) (u := u)
      ((abs_nonneg _).trans (half_domination h₁ h₂ z)) (half_domination h₁ h₂ z)
    have hsum : M z+F z = L₁ z := by unfold M F commonHalf signedHalf; ring
    have hsub : M z-F z = L₂ z := by unfold M F commonHalf signedHalf; ring
    rwa [hsum,hsub] at hh
  have h := integral_mono ((iM.integrable (by norm_num)).const_mul (u^2))
    (id.add (hdelta.const_mul (u^2/(√2-1)))) hp
  rw [integral_const_mul,hm,mul_one,integral_add' id (hdelta.const_mul _)] at h
  change u^2 ≤ (∫ z, ((δ z-u)^2*L₁ z+(δ z+u)^2*L₂ z)/2 ∂P) +
    ∫ z, (u^2/(√2-1))*(R z-M z) ∂P at h
  rw [integral_div,integral_add d₁ d₂,integral_const_mul,
    integral_sub (hR.integrable (by norm_num)) (iM.integrable (by norm_num)),hm] at h
  have hd : (0:ℝ) < √2-1 := by
    have h' := (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mpr (by norm_num : (1:ℝ)^2 < 2)
    linarith
  have hx := mul_le_mul_of_nonneg_left (sub_le_sub_right hbound 1)
    (div_nonneg (sq_nonneg u) hd.le)
  rw [show u^2*(1-(√A-1)/(√2-1)) = u^2-u^2/(√2-1)*(√A-1) by ring]
  linarith only [h,hx]

end
end V8.RealModel


