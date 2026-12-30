import Paper.Extension
import Paper.CubeTail
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Artanh

set_option autoImplicit false

namespace Paper

open scoped BigOperators ProbabilityTheory
open MeasureTheory ProbabilityTheory

variable {T : ℕ}

noncomputable def baselineConstant (ε : ℝ) : ℝ := min (1/2) (ε/8)

noncomputable def baselineGain (ε : ℝ) (T : ℕ) (ℓ : ℝ) : ℝ :=
  baselineConstant ε / Real.sqrt ((T : ℝ) * ℓ)

noncomputable def baselineSlope (ε : ℝ) (T : ℕ) (ℓ : ℝ) : ℝ :=
  Real.artanh (baselineGain ε T ℓ)

noncomputable def baselineThreshold (ε : ℝ) (T : ℕ) (ℓ : ℝ) : ℝ :=
  ε / (2 * baselineSlope ε T ℓ)

private theorem artanh_pos_le_four_thirds {μ : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1/2) :
    0 < Real.artanh μ ∧ Real.artanh μ ≤ 4*μ/3 := by
  have hμI : μ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hplus : 0 < 1 + μ := by linarith
  have hminus : 0 < 1 - μ := by linarith
  have hsq : 0 < 1 - μ^2 := by nlinarith [mul_nonneg hμ.le (sub_nonneg.mpr hμ₁)]
  constructor
  · rw [Real.artanh_eq_half_log hμI]
    exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div hminus).2 (by linarith)))
  · have ha : Real.artanh μ = Real.log (1 + μ) - Real.log (1 - μ^2) / 2 := by
      rw [Real.artanh_eq_half_log hμI, Real.log_div hplus.ne' hminus.ne',
        show 1-μ^2 = (1+μ)*(1-μ) by ring, Real.log_mul hplus.ne' hminus.ne']
      ring
    have hl₁ : Real.log (1+μ) ≤ μ := by linarith [Real.log_le_sub_one_of_pos hplus]
    have hl₂ : -Real.log (1-μ^2) ≤ μ^2 / (1-μ^2) := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hsq)
      rw [Real.log_inv, show (1-μ^2)⁻¹ - 1 = μ^2 / (1-μ^2) by field_simp; ring] at h
      exact h
    have hl₃ : μ^2 / (1-μ^2) ≤ 2*μ/3 := by
      apply (div_le_iff₀ hsq).2
      have hf := mul_nonneg (mul_nonneg hμ.le (sub_nonneg.mpr hμ₁)) (show 0 ≤ 2*μ+4 by linarith)
      nlinarith
    rw [ha]
    linarith

theorem baseline_gain_bounds {ε ℓ : ℝ} (hε : 0 < ε) (hT : 0 < T) (hℓ : 1 ≤ ℓ) :
    0 < baselineGain ε T ℓ ∧ baselineGain ε T ℓ ≤ 1/2 := by
  have hc₀ : 0 < baselineConstant ε := lt_min (by norm_num) (by linarith)
  have hc₁ : baselineConstant ε ≤ 1/2 := min_le_left _ _
  have hT₁ : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hden : 1 ≤ Real.sqrt ((T : ℝ)*ℓ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hT₁ hℓ)
  exact ⟨div_pos hc₀ (by linarith), (div_le_self hc₀.le hden).trans hc₁⟩

theorem baseline_threshold_window {ε ℓ : ℝ} (hε : 0 < ε) (hT : 0 < T) (hℓ : 1 ≤ ℓ) :
    (3 : ℝ) * Real.sqrt ((T : ℝ)*ℓ) ≤ baselineThreshold ε T ℓ ∧
      (T : ℝ)*baselineGain ε T ℓ ≤ Real.sqrt ((T : ℝ)*ℓ)/2 ∧
      ((baselineThreshold ε T ℓ - T*baselineGain ε T ℓ)^2)/(2*T) ≥ 3*ℓ := by
  let c := baselineConstant ε
  let D := Real.sqrt ((T : ℝ)*ℓ)
  let μ := baselineGain ε T ℓ
  let a := baselineSlope ε T ℓ
  let s := baselineThreshold ε T ℓ
  have hT₀ : 0 < (T : ℝ) := by exact_mod_cast hT
  have hℓ₀ : 0 < ℓ := by linarith
  have hD : 0 < D := Real.sqrt_pos.mpr (mul_pos hT₀ hℓ₀)
  obtain ⟨hμ, hμ₁⟩ := baseline_gain_bounds hε hT hℓ
  obtain ⟨ha, ha₁⟩ := artanh_pos_le_four_thirds hμ hμ₁
  change 0 < a at ha
  change a ≤ 4 * μ / 3 at ha₁
  have hDμ : D * μ = c := by
    change D * (c / D) = c
    rw [← mul_div_assoc]; exact mul_div_cancel_left₀ c hD.ne'
  have hDsq : D^2 = (T : ℝ)*ℓ := Real.sq_sqrt (mul_nonneg hT₀.le hℓ₀.le)
  have hc₁ : c ≤ 1/2 := min_le_left _ _
  have hc₂ : 8*c ≤ ε := by
    change 8 * min (1/2 : ℝ) (ε/8) ≤ ε
    linarith [min_le_right (1/2 : ℝ) (ε/8)]
  have hs : 3 * D ≤ s := by
    change 3 * D ≤ ε / (2*a)
    apply (le_div_iff₀ (show 0 < 2*a by positivity)).2
    calc
      _ ≤ (3 * D) * (2 * (4 * μ / 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha₁ (by norm_num)) (by positivity)
      _ = 8*c := by nlinarith [hDμ]
      _ ≤ _ := hc₂
  have hmean : (T : ℝ)*μ ≤ D/2 := by
    apply (mul_le_mul_iff_of_pos_right hD).mp
    calc
      _ = (T : ℝ)*c := by nlinarith [hDμ]
      _ ≤ (T : ℝ)*ℓ/2 := by nlinarith [mul_nonneg hT₀.le (sub_nonneg.mpr (show c ≤ ℓ/2 by linarith))]
      _ = _ := by nlinarith [hDsq]
  refine ⟨hs, hmean, ?_⟩
  change (3 : ℝ)*ℓ ≤ (s - T*μ)^2 / (2*T)
  apply (le_div_iff₀ (by positivity)).2
  have hW : (5/2 : ℝ)*D ≤ s - T*μ := by linarith
  have hsq := pow_le_pow_left₀ (show 0 ≤ (5/2 : ℝ)*D by positivity) hW 2
  nlinarith

private noncomputable def baselineBitWeight (μ : ℝ) (b : Bool) : ℝ :=
  if b then truthProb μ else 1 - truthProb μ

private theorem baselineBitWeight_nonneg {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    0 ≤ baselineBitWeight μ b := by
  cases b <;> simp [baselineBitWeight, truthProb] <;> linarith [hμ.1, hμ.2]

private theorem baselineBitWeight_sum (μ : ℝ) : ∑ b, baselineBitWeight μ b = 1 := by
  simp [baselineBitWeight]

private theorem baselineBit_centered_mgf_le {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    (∑ b, baselineBitWeight μ b * Real.exp (z * (sign b - μ))) ≤ Real.exp (z^2/2) := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨truthProb μ, by unfold truthProb; constructor <;> linarith [hμ.1,hμ.2]⟩
  let M := bernoulliMeasure true false p
  let X (b : Bool) := sign b - μ
  let _ : IsProbabilityMeasure M := by unfold M; infer_instance
  have hX : AEMeasurable X M := Measurable.of_discrete.aemeasurable
  have hb : ∀ᵐ b ∂M, X b ∈ Set.Icc (-1-μ) (1-μ) :=
    Filter.Eventually.of_forall (fun b => by cases b <;> simp [X, sign])
  have hz : ∫ b, X b ∂M = 0 := by
    unfold M
    rw [integral_bernoulliMeasure]
    simp [X, p, truthProb, sign, smul_eq_mul]
    ring
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hX hb hz).mgf_le z
  unfold mgf M at h
  rw [integral_bernoulliMeasure] at h
  have he : (1-μ) - (-1-μ) = (2 : ℝ) := by ring
  simpa [he, p, X, baselineBitWeight, smul_eq_mul] using h

theorem baseline_slope_bounds {ε ℓ : ℝ} (hε : 0 < ε) (hT : 0 < T) (hℓ : 1 ≤ ℓ) :
    0 < baselineSlope ε T ℓ ∧ baselineSlope ε T ℓ ≤ 4*baselineGain ε T ℓ/3 :=
  let ⟨h₁,h₂⟩ := baseline_gain_bounds hε hT hℓ
  artanh_pos_le_four_thirds h₁ h₂

noncomputable def rowSignSumOn (I : Finset (Fin T)) (u : Row T) : ℝ :=
  ∑ t ∈ I, sign (u t)

private theorem centered_selected_sign_mgf_le {μ : ℝ} (hμ : 0 ≤ μ ∧ μ ≤ 1)
    (I : Finset (Fin T)) (z : ℝ) :
    ∑ u : Row T, (productMask (fun _ => μ) (fun _ => hμ)).weight u *
      Real.exp (z * (rowSignSumOn I u - I.card * μ)) ≤ Real.exp (T*z^2/2) := by
  classical
  let f (t : Fin T) (b : Bool) :=
    baselineBitWeight μ b * if t ∈ I then Real.exp (z * (sign b - μ)) else 1
  have hEx (u : Row T) : Real.exp (z * (rowSignSumOn I u - I.card * μ)) =
      ∏ t, (if t ∈ I then Real.exp (z * (sign (u t) - μ)) else 1) := by
    rw [← Finset.prod_filter]
    have hFilter : (Finset.univ.filter fun t : Fin T => t ∈ I) = I := by ext t; simp
    rw [hFilter, ← Real.exp_sum]
    congr 1
    simp only [rowSignSumOn, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hnonneg (t : Fin T) : 0 ≤ ∑ b, f t b := Finset.sum_nonneg fun b _ =>
    mul_nonneg (baselineBitWeight_nonneg hμ b) (by split <;> positivity)
  have hf (t : Fin T) : ∑ b, f t b ≤ Real.exp (z^2/2) := by
    by_cases ht : t ∈ I
    · simpa only [f, ht, ite_true] using baselineBit_centered_mgf_le hμ z
    · simp only [f, ht, ite_false, mul_one, baselineBitWeight_sum]
      exact Real.one_le_exp_iff.mpr (by positivity)
  calc
    _ = ∑ u : Row T, ∏ t, f t (u t) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [hEx, Finset.prod_mul_distrib]
      rfl
    _ = ∏ t, ∑ b, f t b := (Fintype.prod_sum f).symm
    _ ≤ ∏ _ : Fin T, Real.exp (z^2/2) := Finset.prod_le_prod₀ (fun t _ => hnonneg t)
      (fun t _ => hf t)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_natCast_mul]
      congr 1
      ring

/-- A uniform upper-tail bound for any subset of the independent biased signs. -/
theorem productMask_signSum_upper_tail (hT : 0 < T) {μ : ℝ} (hμ : 0 ≤ μ ∧ μ ≤ 1)
    (I : Finset (Fin T)) (s : ℝ) (hs : T*μ ≤ s) :
    (∑ u : Row T, if s < rowSignSumOn I u then
        (productMask (fun _ => μ) (fun _ => hμ)).weight u else 0) ≤
      Real.exp (-((s-T*μ)^2/(2*T))) := by
  let p : MaskLaw T := productMask (fun _ => μ) (fun _ => hμ)
  let d := s - (T : ℝ)*μ
  let a := d / (T : ℝ)
  have hT₀ : 0 < (T : ℝ) := by exact_mod_cast hT
  have hd : 0 ≤ d := sub_nonneg.mpr hs
  have ha : 0 ≤ a := div_nonneg hd hT₀.le
  have hcard : (I.card : ℝ) ≤ T := by exact_mod_cast (by simpa using I.card_le_univ : I.card ≤ T)
  have hsub : (I.card : ℝ)*μ ≤ T*μ := mul_le_mul_of_nonneg_right hcard hμ.1
  change (∑ u, if s < rowSignSumOn I u then p.weight u else 0) ≤ _
  calc
    _ ≤ ∑ u : Row T, Real.exp (-a*d) *
        (p.weight u * Real.exp (a * (rowSignSumOn I u - I.card*μ))) := by
      apply Finset.sum_le_sum
      intro u _
      split
      · rename_i hu
        have hc : 0 ≤ -a*d + a*(rowSignSumOn I u - I.card*μ) := by
          unfold d
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hu.le), mul_nonneg ha (sub_nonneg.mpr hsub)]
        calc
          _ = p.weight u * 1 := by rw [mul_one]
          _ ≤ p.weight u * Real.exp (-a*d+a*(rowSignSumOn I u - I.card*μ)) :=
            mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hc) (p.nonneg _)
          _ = _ := by rw [Real.exp_add]; ring
      · exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (p.nonneg _) (Real.exp_nonneg _))
    _ ≤ Real.exp (-a*d) * Real.exp (T*a^2/2) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (centered_selected_sign_mgf_le hμ I a) (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_add]
      change Real.exp (-a*d + T*a^2/2) = Real.exp (-(d^2/(2*T)))
      congr 1
      unfold a
      field_simp
      ring

theorem uniformMask_signSum_lower_tail (hT : 0 < T) {s : ℝ} (hs : 0 ≤ s) :
    (∑ u : Row T, if rowSignSumOn Finset.univ u < -s then (uniformMask T).weight u else 0) ≤
      Real.exp (-(s^2/(2*T))) := by
  let a := s / Real.sqrt T
  have ha : 0 ≤ a := div_nonneg hs (Real.sqrt_nonneg _)
  calc
    _ ≤ uniformMean (fun y : Row T => if normalizedSignSum y ≤ -a then 1 else 0) := by
      unfold uniformMean
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro y _
      split
      · rename_i hy
        have h := div_le_div_of_nonneg_right hy.le (Real.sqrt_nonneg (T : ℝ))
        change normalizedSignSum y ≤ -s / Real.sqrt T at h
        rw [neg_div] at h
        simp only [show normalizedSignSum y ≤ -a from h, ite_true]
        rfl
      · split <;> positivity
    _ ≤ Real.exp (-(a^2/2)) := normalizedSignSum_lower_tail hT a ha
    _ = _ := by
      unfold a
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      congr 1
      ring

noncomputable def baselineCenter (μ : ℝ) (T : ℕ) : ℝ := (Real.sqrt (1-μ^2))^T

private theorem one_add_sign_eq_exp {μ : ℝ} (hμ : 0 ≤ μ ∧ μ < 1) (b : Bool) :
    1 + μ * sign b = Real.sqrt (1-μ^2) * Real.exp (Real.artanh μ * sign b) := by
  have hpos₁ : 0 < 1 + μ := by linarith [hμ.1]
  have hpos₂ : 0 < 1 - μ := by linarith [hμ.2]
  have hs : 0 ≤ 1 - μ^2 := by
    nlinarith [mul_nonneg hμ.1 (sub_nonneg.mpr hμ.2.le)]
  have hi : μ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hμ.1], hμ.2⟩
  cases b
  · simp only [sign, Bool.false_eq_true, ite_false, mul_neg_one, ← sub_eq_add_neg]
    rw [Real.exp_neg, Real.exp_artanh hi, ← Real.sqrt_inv, ← Real.sqrt_mul hs]
    have he : (1-μ^2)*((1+μ)/(1-μ))⁻¹ = (1-μ)^2 := by
      rw [inv_div]
      field_simp
      ring
    rw [he, Real.sqrt_sq hpos₂.le]
  · simp only [sign, ite_true, mul_one]
    rw [Real.exp_artanh hi, ← Real.sqrt_mul hs]
    have he : (1-μ^2)*((1+μ)/(1-μ)) = (1+μ)^2 := by field_simp; ring
    rw [he, Real.sqrt_sq hpos₁.le]

theorem flatProductDensity_eq_exp {μ : ℝ} (hμ : 0 ≤ μ ∧ μ < 1) (u : Row T) :
    flatProductDensity μ u =
      baselineCenter μ T * Real.exp (Real.artanh μ * rowSignSumOn Finset.univ u) := by
  simp only [flatProductDensity, one_add_sign_eq_exp hμ, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, baselineCenter,
    ← Real.exp_sum, rowSignSumOn, Finset.mul_sum]

end Paper
