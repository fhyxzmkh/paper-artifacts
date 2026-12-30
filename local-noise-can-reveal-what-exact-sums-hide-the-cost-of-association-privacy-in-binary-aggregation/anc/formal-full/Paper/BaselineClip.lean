import Paper.BaselineApprox
import Paper.BaselineTV
import Paper.SymmetricConstruction

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {T n : ℕ}

noncomputable def baselineClipLower (ε μ : ℝ) (T : ℕ) : ℝ :=
  baselineCenter μ T * Real.exp (-ε/2)

noncomputable def baselineClipUpper (ε μ : ℝ) (T : ℕ) : ℝ :=
  baselineCenter μ T * Real.exp (ε/2)

noncomputable def baselineClippedDensity (ε μ : ℝ) (u : Row T) : ℝ :=
  min (baselineClipUpper ε μ T) (max (baselineClipLower ε μ T) (flatProductDensity μ u))

theorem baselineClipLower_pos (ε : ℝ) {μ : ℝ} (hμ : 0 ≤ μ ∧ μ < 1) :
    0 < baselineClipLower ε μ T :=
  mul_pos (baselineCenter_pos hμ) (Real.exp_pos _)

theorem baselineClipUpper_eq (ε μ : ℝ) :
    baselineClipUpper ε μ T = Real.exp ε * baselineClipLower ε μ T := by
  unfold baselineClipUpper baselineClipLower
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

theorem baselineClippedDensity_bounds {ε μ : ℝ} (hε : 0 ≤ ε) (hμ : 0 ≤ μ ∧ μ < 1)
    (u : Row T) :
    baselineClipLower ε μ T ≤ baselineClippedDensity ε μ u ∧
      baselineClippedDensity ε μ u ≤ baselineClipUpper ε μ T := by
  refine ⟨le_min ?_ (le_max_left _ _), min_le_left _ _⟩
  rw [baselineClipUpper_eq]
  exact le_mul_of_one_le_left (baselineClipLower_pos ε hμ).le (Real.one_le_exp_iff.mpr hε)

noncomputable def baselineClippedMask {ε μ : ℝ} (hε : 0 ≤ ε)
    (hμ : 0 ≤ μ ∧ μ < 1) : MaskLaw T := by
  classical
  let g : Row T → ℝ := baselineClippedDensity ε μ
  have hg (u : Row T) : 0 < g u :=
    (baselineClipLower_pos ε hμ).trans_le (baselineClippedDensity_bounds hε hμ u).1
  have hs : 0 < ∑ u : Row T, g u :=
    Finset.sum_pos (fun u _ => hg u) ⟨fun _ => true, Finset.mem_univ _⟩
  exact ⟨fun u => g u / ∑ v, g v, fun u => div_nonneg (hg u).le hs.le, by
    rw [← Finset.sum_div, div_self hs.ne']⟩

theorem baselineClippedMask_weight {ε μ : ℝ} (hε : 0 ≤ ε) (hμ : 0 ≤ μ ∧ μ < 1)
    (u : Row T) :
    (baselineClippedMask hε hμ).weight u =
      baselineClippedDensity ε μ u / ∑ v : Row T, baselineClippedDensity ε μ v := rfl

theorem baselineClippedMask_weight_pos {ε μ : ℝ} (hε : 0 ≤ ε) (hμ : 0 ≤ μ ∧ μ < 1)
    (u : Row T) : 0 < (baselineClippedMask hε hμ).weight u := by
  rw [baselineClippedMask_weight]
  have hg (v : Row T) : 0 < baselineClippedDensity ε μ v :=
    (baselineClipLower_pos ε hμ).trans_le (baselineClippedDensity_bounds hε hμ v).1
  exact div_pos (hg u) (Finset.sum_pos (fun v _ => hg v) ⟨u, Finset.mem_univ u⟩)

theorem baselineClippedMask_pure {ε μ : ℝ} (hε : 0 ≤ ε) (hμ : 0 ≤ μ ∧ μ < 1) :
    PureLDP (baselineClippedMask hε hμ : MaskLaw T).channel ε := by
  intro x x' y
  change (baselineClippedMask hε hμ).weight (maskWith x y) ≤
    Real.exp ε * (baselineClippedMask hε hμ).weight (maskWith x' y)
  rw [baselineClippedMask_weight, baselineClippedMask_weight, ← mul_div_assoc]
  have hg (v : Row T) : 0 < baselineClippedDensity ε μ v :=
    (baselineClipLower_pos ε hμ).trans_le (baselineClippedDensity_bounds hε hμ v).1
  apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg (fun v _ => (hg v).le))
  refine (baselineClippedDensity_bounds hε hμ _).2.trans ?_
  rw [baselineClipUpper_eq]
  exact mul_le_mul_of_nonneg_left (baselineClippedDensity_bounds hε hμ _).1 (Real.exp_nonneg _)

theorem baselineCenter_le_one {μ : ℝ} : baselineCenter μ T ≤ 1 := by
  unfold baselineCenter
  exact pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by nlinarith))

theorem baselineClippedDensity_L1 {ε ℓ : ℝ} (hε : 0 < ε) (hT : 0 < T) (hℓ : 1 ≤ ℓ) :
    let μ := baselineGain ε T ℓ
    uniformMean (fun u : Row T => |baselineClippedDensity ε μ u - flatProductDensity μ u|) ≤
      2 * Real.exp (-3*ℓ) := by
  classical
  dsimp only
  let μ := baselineGain ε T ℓ
  let a := baselineSlope ε T ℓ
  let s := baselineThreshold ε T ℓ
  let S : Row T → ℝ := rowSignSumOn Finset.univ
  obtain ⟨hμ₀,hμ₁⟩ := baseline_gain_bounds hε hT hℓ
  have hμ : 0 ≤ μ ∧ μ < 1 := ⟨hμ₀.le,hμ₁.trans_lt (by norm_num)⟩
  have ha : 0 < a := (baseline_slope_bounds hε hT hℓ).1
  obtain ⟨hs,hmean,hwindow⟩ := baseline_threshold_window hε hT hℓ
  have hT₀ : 0 < (T : ℝ) := by exact_mod_cast hT
  have hsmean : (T : ℝ)*μ ≤ s := by nlinarith [Real.sqrt_nonneg ((T : ℝ)*ℓ)]
  have hmean₀ : 0 ≤ (T : ℝ)*μ := mul_nonneg hT₀.le hμ.1
  have hs₀ : 0 ≤ s := hmean₀.trans hsmean
  have hsa : a*s = ε/2 := by
    change a * (ε / (2*a)) = ε/2
    field_simp
  let p : MaskLaw T := productMask (fun _ => μ) (fun _ => ⟨hμ.1,hμ.2.le⟩)
  let N : ℝ := Fintype.card (Row T)
  have hN : 0 < N := by
    change 0 < (Fintype.card (Row T) : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Row T))
  have hmatrix (u : Row T) :
      flatProductDensity μ u = N * p.weight u :=
    flatProductDensity_eq_productMask μ ⟨hμ.1,hμ.2.le⟩ u
  have hp0 (u : Row T) : 0 ≤ flatProductDensity μ u := by
    rw [hmatrix]
    exact mul_nonneg hN.le (p.nonneg _)
  have hl : baselineClipLower ε μ T ≤ 1 := by
    unfold baselineClipLower
    calc
      _ ≤ (1 : ℝ) * Real.exp (-ε/2) :=
        mul_le_mul_of_nonneg_right baselineCenter_le_one (Real.exp_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hF (u : Row T) :
      flatProductDensity μ u = baselineCenter μ T * Real.exp (a*S u) :=
    flatProductDensity_eq_exp hμ u
  have hFl (u : Row T) (hu : -s ≤ S u) : baselineClipLower ε μ T ≤ flatProductDensity μ u := by
    rw [hF, baselineClipLower]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (baselineCenter_pos hμ).le
    linarith [mul_le_mul_of_nonneg_left hu ha.le]
  have hFu (u : Row T) (hu : S u ≤ s) : flatProductDensity μ u ≤ baselineClipUpper ε μ T := by
    rw [hF, baselineClipUpper]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (baselineCenter_pos hμ).le
    linarith [mul_le_mul_of_nonneg_left hu ha.le]
  have hFl' (u : Row T) (hu : S u < -s) : flatProductDensity μ u ≤ baselineClipLower ε μ T := by
    rw [hF, baselineClipLower]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (baselineCenter_pos hμ).le
    linarith [mul_le_mul_of_nonneg_left hu.le ha.le]
  have hFu' (u : Row T) (hu : s < S u) : baselineClipUpper ε μ T ≤ flatProductDensity μ u := by
    rw [hF, baselineClipUpper]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (baselineCenter_pos hμ).le
    linarith [mul_le_mul_of_nonneg_left hu.le ha.le]
  have hpoint (u : Row T) :
      |baselineClippedDensity ε μ u - flatProductDensity μ u| / N ≤
        (if s < S u then p.weight u else 0) +
          (if S u < -s then (uniformMask T).weight u else 0) := by
    by_cases hhi : s < S u
    · have hlo : ¬ S u < -s := by linarith
      have hle := (baselineClippedDensity_bounds hε.le hμ u).2.trans (hFu' u hhi)
      rw [ite_eq_left hhi, ite_eq_right hlo, add_zero, abs_of_nonpos (sub_nonpos.mpr hle)]
      apply (div_le_iff₀ hN).2
      rw [mul_comm, ← hmatrix]
      linarith [(baselineClippedDensity_bounds hε.le hμ u).1, baselineClipLower_pos (T := T) ε hμ]
    · by_cases hlo : S u < -s
      · have hle := (hFl' u hlo).trans (baselineClippedDensity_bounds hε.le hμ u).1
        have he : baselineClippedDensity ε μ u = baselineClipLower ε μ T := by
          unfold baselineClippedDensity
          rw [max_eq_left (hFl' u hlo)]
          apply min_eq_right
          rw [baselineClipUpper_eq]
          exact le_mul_of_one_le_left (baselineClipLower_pos ε hμ).le
            (Real.one_le_exp_iff.mpr hε.le)
        rw [ite_eq_right hhi, ite_eq_left hlo, zero_add, abs_of_nonneg (sub_nonneg.mpr hle), he]
        change (_ : ℝ)/N ≤ 1/N
        exact div_le_div_of_nonneg_right (by linarith [hp0 u]) hN.le
      · have he : baselineClippedDensity ε μ u = flatProductDensity μ u := by
          unfold baselineClippedDensity
          rw [max_eq_right (hFl u (le_of_not_gt hlo)), min_eq_right (hFu u (le_of_not_gt hhi))]
        simp [he, hhi, hlo]
  have hS : 3*ℓ ≤ s^2/(2*T) := by
    apply hwindow.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (sub_nonneg.mpr hsmean) (by linarith) _
  calc
    _ = ∑ u : Row T, |baselineClippedDensity ε μ u - flatProductDensity μ u| / N := by
      rw [uniformMean, Finset.sum_div]
    _ ≤ ∑ u : Row T, ((if s < S u then p.weight u else 0) +
      (if S u < -s then (uniformMask T).weight u else 0)) := Finset.sum_le_sum (fun u _ => hpoint u)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, two_mul]
      exact add_le_add
        ((productMask_signSum_upper_tail hT ⟨hμ.1,hμ.2.le⟩ Finset.univ s hsmean).trans
          (Real.exp_le_exp.mpr (by linarith)))
        ((uniformMask_signSum_lower_tail hT hs₀).trans (Real.exp_le_exp.mpr (by linarith)))

end Paper

