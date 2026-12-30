import Paper.BaselineClipGain
import Paper.BaselineNumeric

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {T n : ℕ}

/-- Proposition 4(1) for the appendix's exact clipped product mask. -/
theorem baseline_clipped_product {ε δ : ℝ} (hε : 0 < ε) (hT : 0 < T) (hn : 2 ≤ n)
    (hδ : 0 < δ ∧ δ ≤ 1) (hc : 1/(n : ℝ) ≤ baselineConstant ε) :
    let hμ := baseline_gain_bounds hε hT (baseline_clip_log_bounds hn hδ).1
    let q : MaskLaw T := baselineClippedMask hε.le ⟨hμ.1.le, hμ.2.trans_lt (by norm_num)⟩
    (∃ g : ℝ, 0 < g ∧ Calibrated q.channel (fun _ => g)) ∧
      PureLDP q.channel ε ∧ Dfb q n ≤ δ ∧
      jointRisk n q.channel ≤ (3 / baselineConstant ε^2 + 1) *
        min 1 ((T : ℝ)*Real.log ((n : ℝ)/δ)/n) := by
  dsimp only
  let ℓ := Real.log (4*(n : ℝ)/δ)
  let L := Real.log ((n : ℝ)/δ)
  obtain ⟨hℓ,hL,hℓL⟩ := baseline_clip_log_bounds hn hδ
  let μ := baselineGain ε T ℓ
  obtain ⟨hμ₀,hμ₁⟩ := baseline_gain_bounds hε hT hℓ
  have hμ : 0 ≤ μ ∧ μ < 1 := ⟨hμ₀.le,hμ₁.trans_lt (by norm_num)⟩
  have ha : 0 < Real.artanh μ := (baseline_slope_bounds hε hT hℓ).1
  let q : MaskLaw T := baselineClippedMask hε.le hμ
  let p : MaskLaw T := productMask (fun _ => μ) (fun _ => ⟨hμ.1,hμ.2.le⟩)
  let t : Fin T := ⟨0,hT⟩
  let g := q.gain t
  have hg : 0 < g := baselineClippedMask_gain_pos hε hμ ha t
  have hcal : Calibrated q.channel (fun _ => g) := baselineClippedMask_calibrated hε hμ ha t
  have hpure := baselineClippedMask_pure (T := T) hε.le hμ
  let η := 2*Real.exp (-3*ℓ)
  have hTV : TV q.weight p.weight ≤ η := baselineClippedMask_TV hε hT hℓ
  have hp : Dfb p n = 0 := productMask_Dfb_eq_zero _ _ (fun _ => hμ.2)
  have hn' : 0 < n := by omega
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hT₀ : 0 < (T : ℝ) := by exact_mod_cast hT
  obtain ⟨hη,hη'⟩ := baseline_clip_error_small hn' hδ
  change 2*((n : ℝ)*η) ≤ δ at hη
  change 4*η ≤ 1/(n : ℝ)^2 at hη'
  have hfb : Dfb q n ≤ δ :=
    (Dfb_le_rowTV q p (baselineClippedMask_weight_pos hε.le hμ) hp).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTV hn₀.le) (by norm_num)).trans hη)
  change (∃ G : ℝ, 0 < G ∧ Calibrated q.channel (fun _ => G)) ∧ PureLDP q.channel ε ∧ Dfb q n ≤ δ ∧ _
  refine ⟨⟨g,hg,hcal⟩,hpure,hfb,?_⟩
  let _ : Nonempty (Fin T) := ⟨t⟩
  let c := baselineConstant ε
  let C := 3/c^2+1
  let r := (T : ℝ)*L/n
  change jointRisk n q.channel ≤ C * min 1 r
  have hc₀ : 0 < c := baselineConstant_pos hε
  have hC : 1 ≤ C := by
    dsimp only [C]
    have h : 0 ≤ (3 : ℝ)/c^2 := by positivity
    linarith
  have hsize : (T : ℝ)*ℓ/n ≤ 3*r := by
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hℓL hT₀.le) hn₀.le
    convert hh using 1; unfold r L; ring
  by_cases hsmall : (T : ℝ)*ℓ ≤ n
  · have hdiff := MaskLaw.gain_abs_sub_le_rowTV q p t
    change |g - p.gain t| ≤ _ at hdiff
    have hpg : p.gain t = μ := productMask_gain _ _ t
    rw [hpg] at hdiff
    have h4ημ : 4*η ≤ μ := hη'.trans (baseline_clip_mu_lower hn' hε hT hℓ hsmall hc)
    have hμg : μ/2 ≤ g := by linarith [(abs_le.mp (hdiff.trans
      (mul_le_mul_of_nonneg_left hTV (by norm_num)))).1]
    have hgn := ScalarRisk.calibrated_gain_mem_Icc hcal t
    have hmul : (n : ℝ)*μ^2 ≤ 4*(n : ℝ)*g^2 := by
      have hs := pow_le_pow_left₀ hμ.1 (show μ ≤ 2*g by linarith) 2
      nlinarith [mul_le_mul_of_nonneg_left hs hn₀.le]
    have hr : r ≤ 1 := (div_le_one hn₀).2
      ((mul_le_mul_of_nonneg_left hL hT₀.le).trans hsmall)
    have hr₀ : 0 ≤ r := by
      have hdn : 1 ≤ (n : ℝ)/δ := (le_div_iff₀ hδ.1).2 (by
        have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith [hδ.2])
      exact div_nonneg (mul_nonneg hT₀.le (Real.log_nonneg hdn)) hn₀.le
    rw [min_eq_right hr, ScalarRisk.jointRisk_mask_eq_max hT hcal, ciSup_const]
    calc
      _ ≤ (1-g^2)/(4*(n : ℝ)*g^2) := ScalarRisk.Rn_le_inversion hn' hgn hg.ne'
      _ ≤ 1/(4*(n : ℝ)*g^2) := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg g]) (by positivity)
      _ ≤ 1/((n : ℝ)*μ^2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hmul
      _ = ((T : ℝ)*ℓ)/((n : ℝ)*c^2) := baseline_gain_risk_scale hn' hε hT hℓ
      _ ≤ (3/c^2)*r := by
        have hh := div_le_div_of_nonneg_right hsize (sq_nonneg c)
        convert hh using 1 <;> ring
      _ ≤ C*r := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hr₀
  · have hlarge : 1 ≤ (T : ℝ)*ℓ/n := by
      rw [le_div_iff₀ hn₀, one_mul]
      exact le_of_lt (lt_of_not_ge hsmall)
    have hr : (1/3 : ℝ) ≤ r := by linarith [hlarge.trans hsize]
    have hm : (1/3 : ℝ) ≤ min 1 r := le_min (by norm_num) hr
    calc
      _ ≤ 1/4 := jointRisk_le_one_quarter n q.channel
      _ ≤ min 1 r := (by norm_num : (1/4 : ℝ) ≤ 1/3).trans hm
      _ ≤ _ := le_mul_of_one_le_left (by linarith) hC

/-- Proposition 4, with a common constant and threshold across both constructions. -/
theorem proposition4_baselines {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ T n : ℕ, 0 < T → N ≤ n →
      (∀ δ : ℝ, 0 < δ ∧ δ ≤ 1 → ∃ q : MaskLaw T,
        (∃ g : ℝ, 0 < g ∧ Calibrated q.channel (fun _ => g)) ∧
        PureLDP q.channel ε ∧ Dfb q n ≤ δ ∧
        jointRisk n q.channel ≤ C*min 1 ((T : ℝ)*Real.log ((n : ℝ)/δ)/n)) ∧
      (∀ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1/2 →
        ∃ g : ℝ, ∃ hg : 0 ≤ g ∧ g ≤ 1,
          let q : MaskLaw T := productMask (fun _ => g) (fun _ => hg)
          Calibrated q.channel (fun _ => g) ∧ ApproxLDP q.channel ε δ₀ ∧ Dfb q n = 0 ∧
          jointRisk n q.channel ≤ C*((T : ℝ)*Real.log (1/δ₀)/n)) := by
  let c := baselineConstant ε
  let C := 3/c^2+1
  have hc₀ : 0 < c := baselineConstant_pos hε
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1/c)
  let N' := max 2 N
  refine ⟨C,hC,N',le_max_left _ _,?_⟩
  intro T n hT hn
  have hn₂ : 2 ≤ n := (le_max_left 2 N).trans hn
  have hn' : 0 < n := by omega
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast ((le_max_right 2 N).trans hn)
  have hnc : 1/(n : ℝ) ≤ c := by
    apply (div_le_iff₀ hn₀).2
    have hh := mul_le_mul_of_nonneg_right (hN.le.trans hNn) hc₀.le
    rw [div_mul_cancel₀ _ hc₀.ne', mul_comm] at hh
    exact hh
  constructor
  · intro δ hδ
    exact ⟨_, baseline_clipped_product hε hT hn₂ hδ hnc⟩
  · intro δ₀ hδ₀
    let ℓ := max 1 (Real.log (1/δ₀))
    let g := baselineGain ε T ℓ
    obtain ⟨hg₀,hg₁⟩ := baseline_gain_bounds hε hT (le_max_left 1 (Real.log (1/δ₀)))
    let hp : 0 ≤ g ∧ g ≤ 1 := ⟨hg₀.le,hg₁.trans (by norm_num)⟩
    obtain ⟨hcal,hldp,hfb,hrisk⟩ := baseline_approximate_product hε hT hn' hδ₀
    refine ⟨g,hp,hcal,hldp,hfb,hrisk.trans ?_⟩
    have ht : 0 ≤ ((T : ℝ)*Real.log (1/δ₀)/n) := by
      have hh : 1 ≤ (1 : ℝ)/δ₀ := (le_div_iff₀ hδ₀.1).2 (by linarith [hδ₀.2])
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hh)) hn₀.le
    have hc : 1/(2*c^2) ≤ C := by
      unfold C
      have hz : 0 < c^2 := by positivity
      rw [show 1/(2*c^2) = (1/2 : ℝ)/c^2 by field_simp]
      linarith [div_le_div_of_nonneg_right (by norm_num : (1/2 : ℝ) ≤ 3) hz.le]
    exact mul_le_mul_of_nonneg_right hc ht

end Paper

