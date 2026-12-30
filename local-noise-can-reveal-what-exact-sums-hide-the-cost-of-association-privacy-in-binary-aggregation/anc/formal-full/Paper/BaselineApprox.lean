import Paper.BaselineTail
import Paper.FeedbackProduct
import Paper.ScalarRisk

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {T n : ℕ}

theorem baselineCenter_pos {μ : ℝ} (hμ : 0 ≤ μ ∧ μ < 1) :
    0 < baselineCenter μ T := by
  unfold baselineCenter
  have hprod := mul_pos (show 0 < 1+μ by linarith [hμ.1]) (sub_pos.mpr hμ.2)
  exact pow_pos (Real.sqrt_pos.mpr (by nlinarith)) _

theorem baselineConstant_pos {ε : ℝ} (hε : 0 < ε) : 0 < baselineConstant ε :=
  lt_min (by norm_num) (by linarith)

theorem baselineGain_sq {ε ℓ : ℝ} (hT : 0 < T) (hℓ : 1 ≤ ℓ) :
    baselineGain ε T ℓ ^ 2 = baselineConstant ε ^ 2 / ((T : ℝ)*ℓ) := by
  unfold baselineGain
  rw [div_pow, Real.sq_sqrt (by positivity)]

private theorem approxLDP_of_bad_mass (Q : Channel T) {ε δ₀ : ℝ}
    (h : ∀ x x', (∑ y, if Real.exp ε * Q.weight x' y < Q.weight x y then
      Q.weight x y else 0) ≤ δ₀) : ApproxLDP Q ε δ₀ := by
  classical
  intro x x' A
  let bad (y : Row T) := if Real.exp ε * Q.weight x' y < Q.weight x y then Q.weight x y else 0
  have hn (y : Row T) : 0 ≤ bad y := by
    unfold bad
    split
    · exact Q.nonneg _ _
    · rfl
  calc
    _ ≤ ∑ y ∈ A, (Real.exp ε * Q.weight x' y + bad y) := by
      apply Finset.sum_le_sum
      intro y _
      unfold bad
      split
      · exact le_add_of_nonneg_left (mul_nonneg (Real.exp_nonneg _) (Q.nonneg _ _))
      · rename_i hy
        exact (le_of_not_gt hy).trans (le_of_eq (add_zero _).symm)
    _ = Real.exp ε * (∑ y ∈ A, Q.weight x' y) + ∑ y ∈ A, bad y := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := add_le_add_right ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun y _ _ => hn y)).trans (h x x')) _

private theorem mask_signSum_diff (x x' y : Row T) :
    rowSignSumOn Finset.univ (maskWith x y) - rowSignSumOn Finset.univ (maskWith x' y) =
      2 * rowSignSumOn (Finset.univ.filter fun t => x t ≠ x' t) (maskWith x y) := by
  unfold rowSignSumOn
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  cases hx : x t <;> cases hx' : x' t <;> cases hy : y t <;>
    norm_num [hx, hx', hy, maskWith, sign, Bool.xor]

theorem approximateProduct_privacy {ε ℓ δ₀ : ℝ} (hε : 0 < ε) (hT : 0 < T) (hℓ : 1 ≤ ℓ)
    (hδ : Real.exp (-3*ℓ) ≤ δ₀) :
    let μ := baselineGain ε T ℓ
    ApproxLDP (productMask (fun _ : Fin T => μ)
      (fun _ => ⟨(baseline_gain_bounds hε hT hℓ).1.le,
        (baseline_gain_bounds hε hT hℓ).2.trans (by norm_num)⟩)).channel ε δ₀ := by
  classical
  dsimp only
  let μ := baselineGain ε T ℓ
  let a := baselineSlope ε T ℓ
  let s := baselineThreshold ε T ℓ
  obtain ⟨hμ₀,hμ₁⟩ := baseline_gain_bounds hε hT hℓ
  have hμ : 0 ≤ μ ∧ μ < 1 := ⟨hμ₀.le, hμ₁.trans_lt (by norm_num)⟩
  have ha : 0 < a := (baseline_slope_bounds hε hT hℓ).1
  obtain ⟨hs,hmean,hwindow⟩ := baseline_threshold_window hε hT hℓ
  have hT₀ : 0 < (T : ℝ) := by exact_mod_cast hT
  have hsmean : (T : ℝ)*μ ≤ s := by nlinarith [Real.sqrt_nonneg ((T : ℝ)*ℓ)]
  let p : MaskLaw T := productMask (fun _ => μ) (fun _ => ⟨hμ.1,hμ.2.le⟩)
  change ApproxLDP p.channel ε δ₀
  have hweight (u : Row T) : (Fintype.card (Row T) : ℝ) * p.weight u =
      baselineCenter μ T * Real.exp (a * rowSignSumOn Finset.univ u) := by
    change p.density u = _
    exact (flatProductDensity_eq_productMask μ ⟨hμ.1,hμ.2.le⟩ u).symm.trans
      (flatProductDensity_eq_exp hμ u)
  have hcard : 0 < (Fintype.card (Row T) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply approxLDP_of_bad_mass
  intro x x'
  let I := Finset.univ.filter fun t => x t ≠ x' t
  have hbad (y : Row T) (hy : Real.exp ε * p.channel.weight x' y < p.channel.weight x y) :
      s < rowSignSumOn I (maskWith x y) := by
    change Real.exp ε * p.weight (maskWith x' y) < p.weight (maskWith x y) at hy
    have hh := mul_lt_mul_of_pos_left hy hcard
    rw [← mul_left_comm, hweight, hweight, ← mul_left_comm, ← Real.exp_add] at hh
    have he := Real.exp_lt_exp.mp
      ((mul_lt_mul_iff_of_pos_left (baselineCenter_pos hμ)).mp hh)
    have hd := mask_signSum_diff x x' y
    change ε / (2*a) < _
    apply (div_lt_iff₀ (show 0 < 2*a by positivity)).2
    change _ = 2 * rowSignSumOn I (maskWith x y) at hd
    nlinarith [congrArg (a * ·) hd]
  calc
    _ ≤ ∑ y : Row T, if s < rowSignSumOn I (maskWith x y) then
        p.weight (maskWith x y) else 0 := by
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : Real.exp ε * p.channel.weight x' y < p.channel.weight x y
      · rw [ite_eq_left hy, ite_eq_left (hbad y hy)]
        exact le_rfl
      · rw [ite_eq_right hy]
        split
        · exact p.nonneg _
        · rfl
    _ = ∑ u : Row T, if s < rowSignSumOn I u then p.weight u else 0 :=
      Fintype.sum_equiv (maskEquiv x) _ _ (fun _ => rfl)
    _ ≤ Real.exp (-((s-T*μ)^2/(2*T))) :=
      productMask_signSum_upper_tail hT ⟨hμ.1,hμ.2.le⟩ I s hsmean
    _ ≤ Real.exp (-3*ℓ) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := hδ

theorem product_equalGain_risk_le {μ : ℝ} (hT : 0 < T) (hn : 0 < n)
    (hμ : 0 < μ ∧ μ ≤ 1) :
    jointRisk n (productMask (fun _ => μ) (fun _ => ⟨hμ.1.le,hμ.2⟩) : MaskLaw T).channel ≤
      1 / (4 * (n : ℝ) * μ^2) := by
  let _ : Nonempty (Fin T) := ⟨⟨0,hT⟩⟩
  rw [ScalarRisk.jointRisk_mask_eq_max hT (productMask_calibrated _ _ (fun _ => hμ.1)), ciSup_const]
  exact (ScalarRisk.Rn_le_inversion hn ⟨hμ.1.le,hμ.2⟩ hμ.1.ne').trans
    (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg μ]) (by positivity))

theorem log_two_ge_half : (1/2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  norm_num at h
  linarith

/-- Proposition 4(2), with the stated equal-gain independent response law. -/
theorem baseline_approximate_product {ε δ₀ : ℝ} (hε : 0 < ε) (hT : 0 < T) (hn : 0 < n)
    (hδ₀ : 0 < δ₀ ∧ δ₀ ≤ 1/2) :
    let ℓ := max 1 (Real.log (1/δ₀))
    let μ := baselineGain ε T ℓ
    let p : MaskLaw T := productMask (fun _ => μ) (fun _ =>
      ⟨(baseline_gain_bounds hε hT (le_max_left 1 (Real.log (1/δ₀)))).1.le,
        (baseline_gain_bounds hε hT (le_max_left 1 (Real.log (1/δ₀)))).2.trans (by norm_num)⟩)
    Calibrated p.channel (fun _ => μ) ∧ ApproxLDP p.channel ε δ₀ ∧ Dfb p n = 0 ∧
      jointRisk n p.channel ≤ (1 / (2 * baselineConstant ε ^ 2)) * ((T : ℝ) * Real.log (1/δ₀) / n) := by
  dsimp only
  let L := Real.log (1/δ₀)
  let ℓ := max 1 L
  have hℓ : 1 ≤ ℓ := le_max_left _ _
  have hL : L ≤ ℓ := le_max_right _ _
  have hL₁ : (1/2 : ℝ) ≤ L := log_two_ge_half.trans
    (Real.log_le_log (by norm_num) ((le_div_iff₀ hδ₀.1).2 (by linarith [hδ₀.2])))
  have hℓL : ℓ ≤ 2*L := max_le (by linarith) (by linarith)
  have hδ : Real.exp (-3*ℓ) ≤ δ₀ := by
    rw [← Real.exp_log hδ₀.1]
    apply Real.exp_le_exp.mpr
    have h : L = -Real.log δ₀ := by unfold L; rw [one_div, Real.log_inv]
    linarith
  let μ := baselineGain ε T ℓ
  obtain ⟨hμ,hμ₁⟩ := baseline_gain_bounds hε hT hℓ
  have hμ' : μ < 1 := hμ₁.trans_lt (by norm_num)
  let p : MaskLaw T := productMask (fun _ => μ) (fun _ => ⟨hμ.le,hμ'.le⟩)
  change Calibrated p.channel _ ∧ ApproxLDP p.channel ε δ₀ ∧ Dfb p n = 0 ∧ _
  refine ⟨productMask_calibrated _ _ (fun _ => hμ), approximateProduct_privacy hε hT hℓ hδ,
    productMask_Dfb_eq_zero _ _ (fun _ => hμ'), ?_⟩
  have hc := baselineConstant_pos hε
  have hT₀ : 0 < (T : ℝ) := by exact_mod_cast hT
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ 1 / (4 * (n : ℝ) * μ^2) := product_equalGain_risk_le hT hn ⟨hμ,hμ'.le⟩
    _ = ((T : ℝ)*ℓ)/(4*(n : ℝ)*baselineConstant ε^2) := by
      change 1 / (4 * (n : ℝ) * baselineGain ε T ℓ ^ 2) = _
      rw [baselineGain_sq hT hℓ]
      have hTℓ : 0 < (T : ℝ)*ℓ := by positivity
      field_simp
    _ ≤ ((T : ℝ)*(2*L))/(4*(n : ℝ)*baselineConstant ε^2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hℓL hT₀.le) (by positivity)
    _ = _ := by ring

end Paper

