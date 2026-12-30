import Paper.Targets
import Paper.SymmetricConstruction
import Paper.Classes
import Paper.ScalarRisk

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

noncomputable def upperOrder (n T : ℕ) (δ : ℝ) : ℕ :=
  min T ⌈8 * momentOrder n T δ⌉₊

theorem momentOrder_bounds (hn : 2 ≤ n) (hT : 0 < T) {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    1 ≤ momentOrder n T δ ∧ momentOrder n T δ ≤ T := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  by_cases hz : δ = 0
  · simpa [momentOrder, hz] using hT'
  have hδ : 0 < δ := lt_of_le_of_ne hδ₀ (Ne.symm hz)
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn'
  have ha : (n : ℝ) ≤ n / δ := le_div_self (by positivity) hδ hδ₁
  have hb := Real.log_le_log (zero_lt_one.trans hn') ha
  unfold momentOrder
  rw [ite_eq_right hz]
  exact ⟨le_min hT' ((le_div_iff₀ hlog).2 (by simpa using hb)), min_le_left _ _⟩

theorem upperOrder_bounds (hn : 2 ≤ n) (hT : 0 < T) {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    1 ≤ upperOrder n T δ ∧ upperOrder n T δ ≤ T ∧
      (upperOrder n T δ : ℝ) ≤ 9 * momentOrder n T δ := by
  let J := momentOrder n T δ
  have hJ : 1 ≤ J := (momentOrder_bounds hn hT hδ₀ hδ₁).1
  have hj₁ : (8 * J) ≤ (⌈8 * J⌉₊ : ℝ) := Nat.le_ceil _
  have hj₂ : (⌈8 * J⌉₊ : ℝ) < 8 * J + 1 := Nat.ceil_lt_add_one (by linarith)
  have hceiling₁ : 1 ≤ ⌈8 * J⌉₊ := by exact_mod_cast (show (1 : ℝ) ≤ ↑⌈8 * J⌉₊ by linarith)
  change 1 ≤ min T ⌈8 * J⌉₊ ∧ min T ⌈8 * J⌉₊ ≤ T ∧ ((min T ⌈8 * J⌉₊ : ℕ) : ℝ) ≤ 9 * J
  refine ⟨le_min hT hceiling₁, min_le_left _ _, ?_⟩
  have hc : ((min T ⌈8 * J⌉₊ : ℕ) : ℝ) ≤ (⌈8 * J⌉₊ : ℝ) := by exact_mod_cast min_le_right T ⌈8*J⌉₊
  linarith

theorem upperOrder_before_full (hn : 2 ≤ n) (hT : 0 < T) {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hs : upperOrder n T δ < T) :
    0 < δ ∧ 8 * momentOrder n T δ ≤ upperOrder n T δ ∧
      Real.log δ = (1 - momentOrder n T δ) * Real.log n := by
  let J := momentOrder n T δ
  let h := upperOrder n T δ
  have hh : h = ⌈8 * J⌉₊ := by
    change min T ⌈8 * J⌉₊ = _
    have hlt : ⌈8 * J⌉₊ < T := by
      by_contra! H
      have hbad : h = T := min_eq_left H
      exact (ne_of_lt hs) hbad
    exact min_eq_right hlt.le
  have hh₈ : 8 * J ≤ (h : ℝ) := hh ▸ Nat.le_ceil _
  have hJ₀ := (momentOrder_bounds hn hT hδ₀ hδ₁).1
  have hT' : (h : ℝ) < T := by exact_mod_cast hs
  have hJT : J < T := by linarith
  have hδ : 0 < δ := by
    by_contra! hδ
    have hz := le_antisymm hδ hδ₀
    simp [J, momentOrder, hz] at hJT
  have hJ : J = Real.log ((n : ℝ) / δ) / Real.log n := by
    have he : J = min (T : ℝ) (Real.log ((n : ℝ) / δ) / Real.log n) := by
      simp [J, momentOrder, hδ.ne']
    rw [he]
    refine min_eq_right ?_
    by_contra! hp
    rw [he, min_eq_left hp.le] at hJT
    exact (lt_irrefl _) hJT
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn'
  have hx := (eq_div_iff hlog.ne').1 hJ
  rw [Real.log_div (by positivity : (n : ℝ) ≠ 0) hδ.ne'] at hx
  refine ⟨hδ, hh₈, ?_⟩
  change Real.log δ = (1 - J) * Real.log n
  linarith

theorem uniformMask_inversion_bound (hn : 0 < n) (hT : 0 < T) {h : ℕ} (hh : 0 < h)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {q : MaskLaw T}
    (hq : Calibrated q.channel (fun _ => extensionGain T h α)) :
    jointRisk n q.channel ≤ ((T : ℝ) * h) / (4 * n * (extensionConstant α)^2) ∧
      coordinateRisk n q.channel ≤ ((T : ℝ) * h) / (4 * n * (extensionConstant α)^2) := by
  let _ : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  let μ := extensionGain T h α
  let c := extensionConstant α
  obtain ⟨hc, _, hμ, hμ₁, _⟩ := extension_gain_bounds hT hh hα₀ hα₁
  have hμpos : 0 < μ := hμ
  have hcpos : 0 < c := hc
  have hμsq : μ^2 = c^2 / ((T : ℝ) * h) := by
    unfold μ extensionGain c
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have hRn : ScalarRisk.Rn n μ ≤ ((T : ℝ) * h) / (4 * n * c^2) := by
    calc
      _ ≤ (1 - μ^2) / (4 * n * μ^2) :=
        ScalarRisk.Rn_le_inversion hn ⟨hμpos.le, hμ₁.trans (by norm_num)⟩ hμpos.ne'
      _ ≤ (1 : ℝ) / (4 * n * μ^2) :=
        div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity)
      _ = _ := by
        rw [hμsq]
        field_simp
  constructor
  · rw [ScalarRisk.jointRisk_mask_eq_max hT hq, ciSup_const]
    exact hRn
  · rw [ScalarRisk.coordinateRisk_calibrated_eq_max hT hq, ciSup_const]
    exact hRn

private theorem growing_poly_bound {x K J δ : ℝ} {h : ℕ}
    (hx : 1 ≤ x) (hK : 0 < K) (hJ : 1 ≤ J) (hδ : 0 < δ)
    (hlogδ : Real.log δ = (1 - J) * Real.log x)
    (hKsq : K^2 ≤ x) (hKx : 2*K ≤ x) (hh : 8*J ≤ h) :
    K*x*(K/x)^(((h : ℝ)+1)/2) ≤ δ/2 := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hδpow : δ = x^(1-J) := by
    rw [Real.rpow_def_of_pos hx₀, mul_comm (Real.log x), ← hlogδ, Real.exp_log hδ]
  have hKsqrt : K ≤ Real.sqrt x := (Real.le_sqrt hK.le hx₀.le).2 hKsq
  have hK_ratio : K/x ≤ x^(-(1/2 : ℝ)) := by
    rw [Real.rpow_neg hx₀.le, ← Real.sqrt_eq_rpow]
    exact (div_le_div_of_nonneg_right hKsqrt hx₀.le).trans_eq Real.sqrt_div_self
  have hpow : (K/x)^(((h : ℝ)+1)/2) ≤ x^(-2*J) := by
    apply (Real.rpow_le_rpow (by positivity) hK_ratio (by positivity)).trans
    rw [← Real.rpow_mul hx₀.le]
    apply Real.rpow_le_rpow_of_exponent_le hx
    linarith
  have hsmall : K*x^(-J) ≤ 1/2 := by
    calc
      _ ≤ K*x^(-1 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hK.le
      _ = K/x := by rw [Real.rpow_neg_one, div_eq_mul_inv]
      _ ≤ _ := (div_le_iff₀ hx₀).2 (by linarith)
  calc
    _ ≤ K*x*x^(-2*J) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = K * (x^(1 : ℝ) * x^(-2*J)) := by rw [Real.rpow_one]; ring
    _ = K * x^(1 - 2*J) := by rw [← Real.rpow_add hx₀]; congr 1; ring
    _ = K * (x^(1-J)*x^(-J)) := by rw [← Real.rpow_add hx₀]; congr 1; ring
    _ = δ*(K*x^(-J)) := by rw [← hδpow]; ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hsmall hδ.le]

private theorem growing_exp_bound {x K a J δ : ℝ}
    (hx : 1 ≤ x) (hK : 0 < K) (ha : 0 < a) (hJ : 1 ≤ J) (hδ : 0 < δ)
    (hlogδ : Real.log δ = (1 - J) * Real.log x)
    (hJn : J^2 ≤ x/16) (hxa : (2/a)^4 ≤ x) (hxK : 16*K/a^2 ≤ x) :
    K*x*Real.exp (-a*x) ≤ δ/2 := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hJx : J ≤ Real.sqrt x / 4 := by
    have H : 4*J ≤ Real.sqrt x := (Real.le_sqrt (by positivity) hx₀.le).2 (by nlinarith)
    linarith
  have hlog : Real.log x ≤ 4*x^(1/4 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx₀ (1/4 : ℝ))
    rw [Real.log_rpow hx₀] at h
    linarith
  have hbase : 2/a ≤ x^(1/4 : ℝ) := by
    calc
      _ = (((2/a : ℝ)^4)^((1/4 : ℝ))) := by
        rw [← Real.rpow_natCast_mul (by positivity)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hxa (by norm_num)
  have htrade : x^(3/4 : ℝ) ≤ a*x/2 := by
    have hprod : x^(3/4 : ℝ) * x^(1/4 : ℝ) = x := by
      rw [← Real.rpow_add hx₀]
      norm_num
    have hpos := Real.rpow_nonneg hx₀.le (3/4 : ℝ)
    have hh : 1 ≤ a/2 * x^(1/4 : ℝ) := by
      have ht := mul_le_mul_of_nonneg_left hbase (show 0 ≤ a/2 by positivity)
      have he : a/2 * (2/a) = 1 := by field_simp
      rw [he] at ht
      exact ht
    have hh' := mul_le_mul_of_nonneg_left hh hpos
    nlinarith
  have hδbudget : Real.exp (-(a*x/2)) ≤ δ := by
    rw [← Real.exp_log hδ]
    apply Real.exp_le_exp.mpr
    have hjlog : (J - 1) * Real.log x ≤ a*x/2 := by
      calc
        _ ≤ J * Real.log x := mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (Real.log_nonneg hx)
        _ ≤ (Real.sqrt x / 4) * (4*x^(1/4 : ℝ)) :=
          mul_le_mul hJx hlog (Real.log_nonneg hx) (by positivity)
        _ = Real.sqrt x * x^(1/4 : ℝ) := by ring
        _ = x^(3/4 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx₀]; norm_num
        _ ≤ _ := htrade
    rw [hlogδ]
    linarith
  have haz : 0 < a*x/2 := by positivity
  have hpow : (a*x/2)^2 / 2 ≤ Real.exp (a*x/2) := by
    simpa using Real.pow_div_factorial_le_exp (a*x/2) haz.le 2
  have hpoly := inv_anti₀ (show 0 < ((a*x/2)^2 / 2) by positivity) hpow
  rw [← Real.exp_neg, inv_div] at hpoly
  have hsmall : K*x*Real.exp (-(a*x/2)) ≤ 1/2 := by
    calc
      _ ≤ K*x*(2 / (a*x/2)^2) := mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = 8*K / (a^2*x) := by field_simp; ring
      _ ≤ _ := by
        have h := (div_le_iff₀ (sq_pos_of_pos ha)).1 hxK
        apply (div_le_iff₀ (by positivity)).2
        nlinarith
  calc
    _ = (K*x*Real.exp (-(a*x/2))) * Real.exp (-(a*x/2)) := by
      rw [mul_assoc (K*x), ← Real.exp_add]
      congr 1
      ring
    _ ≤ (1/2) * δ := mul_le_mul hsmall hδbudget (Real.exp_nonneg _) (by norm_num)
    _ = _ := by ring

/-- The appendix's ceiling choice meets every positive tolerance in the small-risk regime,
given the stated growing-order smoothing expression and without a relation imposed on T,n. -/
theorem growing_order_expression_le_tolerance {K a : ℝ} (hK : 0 < K) (ha : 0 < a) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n T : ℕ, N ≤ n → 0 < T → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      (T : ℝ) * momentOrder n T δ / n < 1/16 → upperOrder n T δ < T →
      K * (n : ℝ) * ((K / n)^(((upperOrder n T δ : ℝ)+1)/2) + Real.exp (-a*n)) ≤ δ := by
  let threshold := max (max (K^2) (2*K)) (max ((2/a)^4) (16*K/a^2))
  let N := max 2 ⌈threshold⌉₊
  refine ⟨N, le_max_left _ _, ?_⟩
  intro n T hn hT δ hδ₀ hδ₁ hs hu
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  have hN : threshold ≤ (n : ℝ) := (Nat.le_ceil threshold).trans (by
    exact_mod_cast (le_max_right 2 ⌈threshold⌉₊).trans hn)
  have hnK₂ : K^2 ≤ (n : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hnK : 2*K ≤ (n : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hna : (2/a)^4 ≤ (n : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hnKa : 16*K/a^2 ≤ (n : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  obtain ⟨hδ, h8, hlogδ⟩ := upperOrder_before_full hn₂ hT hδ₀ hδ₁ hu
  obtain ⟨hJ, hJT⟩ := momentOrder_bounds hn₂ hT hδ₀ hδ₁
  have hJn : (momentOrder n T δ)^2 ≤ (n : ℝ) / 16 := by
    have hprod := (div_lt_iff₀ hn₀).1 hs
    have h₀ := mul_le_mul_of_nonneg_right hJT (zero_le_one.trans hJ)
    nlinarith
  have hp := growing_poly_bound hn' hK hJ hδ hlogδ hnK₂ hnK h8
  have he := growing_exp_bound hn' hK ha hJ hδ hlogδ hJn hna hnKa
  rw [mul_add]
  linarith

noncomputable def uniformRateUpperConstant (ε : ℝ) : ℝ :=
  max 4 (9 / (4 * (extensionConstant (extensionBudgetFraction ε))^2))

theorem uniformRateUpperConstant_pos (ε : ℝ) : 0 < uniformRateUpperConstant ε :=
  (show 0 < (4 : ℝ) by norm_num).trans_le (le_max_left _ _)

theorem upperOrder_small_risks (hn : 2 ≤ n) (hT : 0 < T) {ε δ : ℝ}
    (hε : 0 < ε) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hs : (T : ℝ) * momentOrder n T δ / n < 1/16) {q : MaskLaw T}
    (hq : Calibrated q.channel (fun _ =>
      extensionGain T (upperOrder n T δ) (extensionBudgetFraction ε))) :
    jointRisk n q.channel ≤ uniformRateUpperConstant ε * rateTarget n T δ ∧
      coordinateRisk n q.channel ≤ uniformRateUpperConstant ε * rateTarget n T δ := by
  let α := extensionBudgetFraction ε
  let c := extensionConstant α
  let J := momentOrder n T δ
  let h := upperOrder n T δ
  obtain ⟨hα₀, hα₁⟩ := extensionBudgetFraction_bounds hε
  obtain ⟨hh, _, hr⟩ := upperOrder_bounds hn hT hδ₀ hδ₁
  have hJ : 1 ≤ J := (momentOrder_bounds hn hT hδ₀ hδ₁).1
  have hn₀ : 0 < n := by omega
  have hc : 0 < c := (extension_gain_bounds hT hh hα₀ hα₁.le).1
  have hrisk := uniformMask_inversion_bound hn₀ hT hh hα₀ hα₁.le hq
  have hβ : ((T : ℝ) * h) / (4 * n * c^2) ≤ uniformRateUpperConstant ε * rateTarget n T δ := by
    have he : rateTarget n T δ = (T : ℝ) * J / n := min_eq_right (by linarith)
    rw [he]
    calc
      _ ≤ ((T : ℝ) * (9 * J)) / (4 * n * c^2) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)) (by positivity)
      _ = (9 / (4 * c^2)) * ((T : ℝ) * J / n) := by
        have hnc : (n : ℝ) ≠ 0 := by exact_mod_cast hn₀.ne'
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hJ)) (Nat.cast_nonneg _))
  exact ⟨hrisk.1.trans hβ, hrisk.2.trans hβ⟩

theorem saturated_feedback_upper (n : ℕ) (hT : 0 < T) {ε δ γ B : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hγ : γ ≤ 1) (hB : 1 ≤ B)
    (hs : 1/16 ≤ (T : ℝ) * momentOrder n T δ / n) :
    ∃ q : MaskLaw T, PureLDP q.channel ε ∧ (∃ μ, Calibrated q.channel μ) ∧
      Regular q.channel γ B ∧ Dfb q n ≤ δ ∧
      jointRisk n q.channel ≤ uniformRateUpperConstant ε * rateTarget n T δ ∧
      coordinateRisk n q.channel ≤ uniformRateUpperConstant ε * rateTarget n T δ := by
  let _ : Nonempty (Fin T) := ⟨⟨0,hT⟩⟩
  let q := equalGainMask hε hT
  have hcal := equalGainMask_calibrated hε hT
  have hr : 1 / 16 ≤ rateTarget n T δ := le_min (by norm_num) hs
  have hbound : 1 / 4 ≤ uniformRateUpperConstant ε * rateTarget n T δ := by
    calc
      _ ≤ 4 * rateTarget n T δ := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have hcc : coordinateRisk n q.channel ≤ 1 / 4 := by
    rw [ScalarRisk.coordinateRisk_calibrated_eq_max hT hcal]
    apply ciSup_le
    intro t
    exact ScalarRisk.Rn_le_quarter _ (ScalarRisk.calibrated_gain_mem_Icc hcal t)
  exact ⟨q, (equalGainMask_exact_private (n := n) hε hT).1, ⟨_, hcal⟩,
    q.channel_regular hγ hB, (equalGainMask_Dfb_eq_zero hε hT).trans_le hδ,
    (jointRisk_le_one_quarter n q.channel).trans hbound, hcc.trans hbound⟩

theorem upperOrder_full_feedback_upper (hn : 2 ≤ n) (hT : 0 < T) {ε δ γ B : ℝ}
    (hε : 0 < ε) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hγ : γ ≤ 1) (hB : 1 ≤ B)
    (hs : (T : ℝ) * momentOrder n T δ / n < 1/16) (hh : upperOrder n T δ = T) :
    ∃ q : MaskLaw T, PureLDP q.channel ε ∧ (∃ μ, Calibrated q.channel μ) ∧
      Regular q.channel γ B ∧ Dfb q n ≤ δ ∧
      jointRisk n q.channel ≤ uniformRateUpperConstant ε * rateTarget n T δ ∧
      coordinateRisk n q.channel ≤ uniformRateUpperConstant ε * rateTarget n T δ := by
  obtain ⟨hm, hp, hcal, hDfb⟩ := uniform_full_order_product n hT hε
  let q := productMask (fun _ : Fin T => extensionGain T T (extensionBudgetFraction ε)) hm
  have hr := upperOrder_small_risks hn hT hε hδ₀ hδ₁ hs (q := q) (by simpa only [hh] using hcal)
  exact ⟨q, hp, ⟨_, hcal⟩, q.channel_regular hγ hB, hDfb.trans_le hδ₀, hr.1, hr.2⟩

theorem optimalRisk_bounds_of_feedback_mask (hT : 0 < T) {q : MaskLaw T}
    {ε δ γ B : ℝ} (hp : PureLDP q.channel ε) (hc : ∃ μ, Calibrated q.channel μ)
    (hr : Regular q.channel γ B) (hd : Dfb q n ≤ δ) :
    optimalRegularJointRisk n T ε δ γ B ≤ jointRisk n q.channel ∧
      optimalCoordinateRisk n T ε δ ≤ coordinateRisk n q.channel := by
  let _ : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have hA : q.channel ∈ admissibleChannels n T ε δ := ⟨hp, hc, (D_le_Dfb q n).trans hd⟩
  exact ⟨csInf_le (admissibleRegularJointRisk_bddBelow (T := T) n ε δ γ B) ⟨_, ⟨hA, hr⟩, rfl⟩,
    csInf_le (admissibleCoordinateRisk_bddBelow (T := T) n ε δ) ⟨_, hA, rfl⟩⟩

end Paper
