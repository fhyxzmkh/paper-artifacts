import Paper.TotalVariation
import Paper.FeedbackProduct
import Paper.UniformConstruction
import Paper.BinomialSmoothing

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {T n h : ℕ}

/-- Independent users may use different mask laws during a one-row replacement. -/
noncomputable def independentMaskTranscriptMass (r : Fin n → MaskLaw T) (a : FeedbackRule n T) :
    Counts n T → ℝ :=
  pushMass (transcript a) (fun u : Matrix n T => ∏ i, (r i).weight (u i))

@[simp] theorem independentMaskTranscriptMass_const (q : MaskLaw T) (a : FeedbackRule n T) :
    independentMaskTranscriptMass (fun _ => q) a = transcriptMass q a := by
  classical
  funext k
  unfold independentMaskTranscriptMass pushMass transcriptMass maskMatrixWeight
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : transcript a u = k <;> simp [h]

noncomputable def walshGap (q p : MaskLaw T) (I : Finset (Fin T)) : ℝ :=
  walshCoeff (fun y => q.density y - p.density y) I

theorem walshGap_eq_moment_sub (q p : MaskLaw T) (I : Finset (Fin T)) :
    walshGap q p I = q.moment I - p.moment I := by
  rw [← q.walshCoeff_density, ← p.walshCoeff_density]
  simp only [walshGap, walshCoeff, rawWalsh, sub_mul, Finset.sum_sub_distrib, sub_div]

noncomputable def smoothingEnergy (n : ℕ) (β : ℝ) (q p : MaskLaw T) : ℝ :=
  ∑ I ∈ (Finset.univ : Finset (Finset (Fin T))).erase ∅,
    (walshGap q p I)^2 * ScalarRisk.binomialNegativeMoment (n - 1) β I.card

private def hybridMaskRows (n : ℕ) (q p : MaskLaw T) (j : ℕ) (i : Fin n) : MaskLaw T :=
  if i.val < j then p else q

private theorem hybridMaskRows_update_same (q p : MaskLaw T) (i : Fin n) :
    Function.update (hybridMaskRows n q p i.val) i q = hybridMaskRows n q p i.val := by
  funext j
  by_cases hji : j = i
  · subst j
    rw [Function.update_self, hybridMaskRows, ite_eq_right (lt_irrefl i.val)]
  · exact Function.update_of_ne hji _ _

private theorem hybridMaskRows_update_next (q p : MaskLaw T) (i : Fin n) :
    Function.update (hybridMaskRows n q p i.val) i p = hybridMaskRows n q p (i.val + 1) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [hybridMaskRows]
  · have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
    have hlt : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [Function.update_of_ne hji, hybridMaskRows, hlt]

set_option maxHeartbeats 600000 in
/-- Hybrid replacement sums a uniform bound on one-user replacements. -/
theorem transcriptMass_le_of_one_row (q p : MaskLaw T) (a : FeedbackRule n T) {e : ℝ}
    (hstep : ∀ (i : Fin n) (r : Fin n → MaskLaw T), (∀ j, r j = q ∨ r j = p) →
      TV (independentMaskTranscriptMass (Function.update r i q) a)
        (independentMaskTranscriptMass (Function.update r i p) a) ≤ e) :
    TV (transcriptMass q a) (transcriptMass p a) ≤ (n : ℝ) * e := by
  let w : ℕ → Counts n T → ℝ := fun j => independentMaskTranscriptMass (hybridMaskRows n q p j) a
  have hzero : hybridMaskRows n q p 0 = fun _ => q := by funext i; simp [hybridMaskRows]
  have htop : hybridMaskRows n q p n = fun _ => p := by
    funext i
    simp [hybridMaskRows, i.isLt]
  have h := TV_chain_le_uniform w n e (fun j hj => by
    let i : Fin n := ⟨j, hj⟩
    have hr (s : Fin n) : hybridMaskRows n q p i.val s = q ∨ hybridMaskRows n q p i.val s = p := by
      unfold hybridMaskRows
      split <;> simp
    have hj := hstep i (hybridMaskRows n q p i.val) hr
    rw [hybridMaskRows_update_same, hybridMaskRows_update_next] at hj
    exact hj)
  simpa only [w, hzero, htop, independentMaskTranscriptMass_const] using h

set_option maxHeartbeats 600000 in
/-- The two-sided distance from an exactly hiding law bounds feedback leakage. -/
theorem Dfb_le_two_comparisons (q p : MaskLaw T) (hq : ∀ y, 0 < q.weight y)
    (hExact : Dfb p n = 0) {E : ℝ}
    (hcompare : ∀ a : FeedbackRule n T, TV (transcriptMass q a) (transcriptMass p a) ≤ E) :
    Dfb q n ≤ 2 * E := by
  have hne : (samePrefixTV q n).Nonempty := by
    let a : FeedbackRule n T := fun _ _ _ => false
    exact ⟨_, a, a, fun _ _ _ _ => rfl, rfl⟩
  unfold Dfb
  apply csSup_le hne
  rintro _ ⟨a, b, hab, rfl⟩
  have hAll := (commonPrefixes_iff_all_of_weight_pos q hq a b).1 hab
  have hmem : TV (transcriptMass p a) (transcriptMass p b) ∈ samePrefixTV p n :=
    ⟨a, b, hAll.common p, rfl⟩
  have hp := le_csSup (samePrefixTV_bddAbove p n) hmem
  have hExact' : sSup (samePrefixTV p n) = 0 := hExact
  rw [hExact'] at hp
  have hc := hcompare a
  have hd := hcompare b
  rw [TV_symm] at hd
  have h₁ := TV_triangle (transcriptMass q a) (transcriptMass p a) (transcriptMass q b)
  have h₂ := TV_triangle (transcriptMass p a) (transcriptMass p b) (transcriptMass q b)
  linarith

theorem feedback_smoothing_from_one_row (q p : MaskLaw T) (β : ℝ) (a : FeedbackRule n T)
    (hstep : ∀ (i : Fin n) (r : Fin n → MaskLaw T), (∀ j, r j = q ∨ r j = p) →
      TV (independentMaskTranscriptMass (Function.update r i q) a)
        (independentMaskTranscriptMass (Function.update r i p) a) ≤
          Real.sqrt (smoothingEnergy n β q p) / 2) :
    TV (transcriptMass q a) (transcriptMass p a) ≤ (n / 2 : ℝ) * Real.sqrt (smoothingEnergy n β q p) := by
  exact (transcriptMass_le_of_one_row q p a hstep).trans_eq (by ring)

theorem productMask_walshGap_low (q : MaskLaw T) (μ : Fin T → ℝ)
    (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1)
    (hm : ∀ I : Finset (Fin T), I.card ≤ h → q.moment I = ∏ t ∈ I, μ t)
    (I : Finset (Fin T)) (hI : I.card ≤ h) :
    walshGap q (productMask μ hμ) I = 0 := by
  rw [walshGap_eq_moment_sub, productMask_moment, hm I hI, sub_self]

theorem mask_density_sq_le_exp (q : MaskLaw T) {ε : ℝ} (hq : PureLDP q.channel ε) :
    uniformMean (fun u => (q.density u)^2) ≤ Real.exp ε := by
  simpa only [MaskLaw.density, averagedMask_maskWeight] using averagedMask_density_sq q.channel ε hq

theorem productMask_walshGap_energy_le (q : MaskLaw T) (μ : Fin T → ℝ)
    (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1) {ε : ℝ} (hq : PureLDP q.channel ε)
    (hc : Calibrated q.channel μ) :
    (∑ I, (walshGap q (productMask μ hμ) I)^2) ≤
      2 * (Real.exp ε + Real.exp (Real.exp ε - 1)) := by
  let p := productMask μ hμ
  change (∑ I, (walshCoeff (fun y => q.density y - p.density y) I)^2) ≤ _
  rw [walsh_parseval]
  have hpoint (y : Row T) : (q.density y - p.density y)^2 ≤
      2 * (q.density y)^2 + 2 * (p.density y)^2 := by
    nlinarith [sq_nonneg (q.density y + p.density y)]
  have h := div_le_div_of_nonneg_right
    (Finset.sum_le_sum (s := Finset.univ) fun y _ => hpoint y)
    (Nat.cast_nonneg (Fintype.card (Row T)))
  have hsum : uniformMean (fun y => (q.density y - p.density y)^2) ≤
      uniformMean (fun y => 2 * (q.density y)^2 + 2 * (p.density y)^2) := h
  simp only [uniformMean_add, uniformMean_const_mul] at hsum
  exact hsum.trans (by linarith [mask_density_sq_le_exp q hq,
    productMask_matching_density_bound q.channel μ hμ ε hq hc])

theorem binomialNegativeMoment_antitone (m : ℕ) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    {j k : ℕ} (hj : j ≤ k) :
    ScalarRisk.binomialNegativeMoment m β k ≤ ScalarRisk.binomialNegativeMoment m β j := by
  unfold ScalarRisk.binomialNegativeMoment
  apply Finset.sum_le_sum
  intro t _
  have ht : (1 : ℝ) ≤ 1 + (t : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_left (ScalarRisk.binomialCountMass_nonneg m t hβ)
    (by positivity) (pow_le_pow_right₀ ht hj)

theorem smoothingEnergy_le_tail (q p : MaskLaw T) {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    {h : ℕ} (hm : ∀ I : Finset (Fin T), I.card ≤ h → walshGap q p I = 0) :
    smoothingEnergy n β q p ≤ (∑ I, (walshGap q p I)^2) *
      ScalarRisk.binomialNegativeMoment (n - 1) β (h + 1) := by
  classical
  unfold smoothingEnergy
  let S := (Finset.univ : Finset (Finset (Fin T))).erase ∅
  let v := ScalarRisk.binomialNegativeMoment (n - 1) β (h + 1)
  calc
    _ ≤ ∑ I ∈ S, (walshGap q p I)^2 * v := by
      apply Finset.sum_le_sum
      intro I _
      by_cases hi : I.card ≤ h
      · simp [hm I hi]
      · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact binomialNegativeMoment_antitone (n - 1) hβ (by omega)
    _ ≤ ∑ I : Finset (Fin T), (walshGap q p I)^2 * v := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      intro I _ _
      exact mul_nonneg (sq_nonneg _) (ScalarRisk.binomialNegativeMoment_nonneg _ _ hβ)
    _ = _ := Finset.sum_mul _ _ _ |>.symm

private theorem pure_mask_weight_pos (q : MaskLaw T) {ε : ℝ} (hp : PureLDP q.channel ε) (y : Row T) :
    0 < q.weight y := by
  have h := (averagedMask_density_bounds q.channel ε hp y).1
  simp only [MaskLaw.density, averagedMask_maskWeight] at h
  have hpos := (div_pos one_pos (Real.exp_pos ε)).trans_le h
  exact pos_of_mul_pos_right hpos (Nat.cast_nonneg _)

noncomputable def smoothingConstant (ε : ℝ) : ℝ :=
  max (Real.sqrt (2 * (Real.exp ε + Real.exp (Real.exp ε - 1)))) (4 * Real.exp ε)

noncomputable def smoothingDecay (ε : ℝ) : ℝ := (1 / Real.exp ε) / 48

theorem smoothingConstant_pos (ε : ℝ) : 0 < smoothingConstant ε :=
  (mul_pos (by norm_num : 0 < (4 : ℝ)) (Real.exp_pos ε)).trans_le (le_max_right _ _)

theorem smoothingDecay_pos (ε : ℝ) : 0 < smoothingDecay ε := by
  unfold smoothingDecay
  positivity

/-- The growing-order smoothing bound follows from the one-row comparison and
the low-moment agreement of the mask with its product response. -/
theorem productMask_feedback_le_negativeMoment {h : ℕ} {ε : ℝ} (hε : 0 < ε)
    (q : MaskLaw T) {μ : Fin T → ℝ} (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1)
    (hq : PureLDP q.channel ε) (hcal : Calibrated q.channel μ)
    (hm : ∀ I : Finset (Fin T), I.card ≤ h → q.moment I = ∏ t ∈ I, μ t)
    (hstep : ∀ (a : FeedbackRule n T) (i : Fin n) (r : Fin n → MaskLaw T),
      (∀ j, r j = q ∨ r j = productMask μ hμ) →
      TV (independentMaskTranscriptMass (Function.update r i q) a)
        (independentMaskTranscriptMass (Function.update r i (productMask μ hμ)) a) ≤
          Real.sqrt (smoothingEnergy n (1 / Real.exp ε) q (productMask μ hμ)) / 2) :
    Dfb q n ≤ (n : ℝ) * Real.sqrt (2 * (Real.exp ε + Real.exp (Real.exp ε - 1))) *
      Real.sqrt (ScalarRisk.binomialNegativeMoment (n - 1) (1 / Real.exp ε) (h + 1)) := by
  let R := Real.exp ε
  let β := 1 / R
  let G := 2 * (Real.exp ε + Real.exp (Real.exp ε - 1))
  let p := productMask μ hμ
  let e := smoothingEnergy n β q p
  have hβ : 0 < β := by unfold β R; positivity
  have hβ₁ : β ≤ 1 := (div_le_one (Real.exp_pos ε)).2 (Real.one_le_exp_iff.mpr hε.le)
  have hμlt (t : Fin T) : μ t < 1 := by
    have hg := mask_gain_le_one_sub_fair q ε hε hq t
    rw [((q.channel_calibrated_iff μ).1 hcal t).2, abs_of_nonneg (hμ t).1] at hg
    exact hg.trans_lt (sub_lt_self 1 hβ)
  have hcomparisons (a : FeedbackRule n T) :
      TV (transcriptMass q a) (transcriptMass p a) ≤ (n/2 : ℝ)*Real.sqrt e :=
    feedback_smoothing_from_one_row q p β a (hstep a)
  have hD : Dfb q n ≤ (n : ℝ) * Real.sqrt e :=
    (Dfb_le_two_comparisons q p (pure_mask_weight_pos q hq)
      (productMask_Dfb_eq_zero μ hμ hμlt) hcomparisons).trans_eq (by ring)
  have htail₀ : 0 ≤ ScalarRisk.binomialNegativeMoment (n - 1) β (h + 1) :=
    ScalarRisk.binomialNegativeMoment_nonneg _ _ ⟨hβ.le, hβ₁⟩
  have he : e ≤ G * ScalarRisk.binomialNegativeMoment (n - 1) β (h + 1) :=
    (smoothingEnergy_le_tail q p ⟨hβ.le, hβ₁⟩
      (fun I hI => productMask_walshGap_low q μ hμ hm I hI)).trans
      (mul_le_mul_of_nonneg_right (productMask_walshGap_energy_le q μ hμ hq hcal) htail₀)
  have hG₀ : 0 ≤ G := by unfold G; positivity
  calc
    _ ≤ (n : ℝ) * Real.sqrt e := hD
    _ ≤ (n : ℝ) * Real.sqrt (G * ScalarRisk.binomialNegativeMoment (n - 1) β (h + 1)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (Nat.cast_nonneg _)
    _ = _ := by rw [Real.sqrt_mul hG₀]; ring

/-- The growing-order smoothing bound follows from the one-row comparison and
the low-moment agreement of the mask with its product response. -/
theorem productMask_feedback_growth_from_one_row (hn : 2 ≤ n) {h : ℕ} {ε : ℝ} (hε : 0 < ε)
    (q : MaskLaw T) {μ : Fin T → ℝ} (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1)
    (hq : PureLDP q.channel ε) (hcal : Calibrated q.channel μ)
    (hm : ∀ I : Finset (Fin T), I.card ≤ h → q.moment I = ∏ t ∈ I, μ t)
    (hstep : ∀ (a : FeedbackRule n T) (i : Fin n) (r : Fin n → MaskLaw T),
      (∀ j, r j = q ∨ r j = productMask μ hμ) →
      TV (independentMaskTranscriptMass (Function.update r i q) a)
        (independentMaskTranscriptMass (Function.update r i (productMask μ hμ)) a) ≤
          Real.sqrt (smoothingEnergy n (1 / Real.exp ε) q (productMask μ hμ)) / 2) :
    Dfb q n ≤ smoothingConstant ε * (n : ℝ) *
      ((smoothingConstant ε / n)^(((h : ℝ)+1)/2) + Real.exp (-smoothingDecay ε * n)) := by
  let R := Real.exp ε
  let β := 1 / R
  let G := 2 * (Real.exp ε + Real.exp (Real.exp ε - 1))
  let C := smoothingConstant ε
  have hβ : 0 < β := by unfold β R; positivity
  have hβ₁ : β ≤ 1 := (div_le_one (Real.exp_pos ε)).2 (Real.one_le_exp_iff.mpr hε.le)
  have hc : 0 < C := smoothingConstant_pos ε
  have hD := productMask_feedback_le_negativeMoment (n := n) hε q hμ hq hcal hm hstep
  have hs : Real.sqrt G * Real.sqrt (ScalarRisk.binomialNegativeMoment (n - 1) β (h + 1)) ≤ C *
      ((C / n)^(((h : ℝ)+1)/2) + Real.exp (-smoothingDecay ε * n)) := by
    calc
      _ ≤ Real.sqrt G * ((4/(n*β))^(((h : ℝ)+1)/2) + Real.exp (-(n*β)/48)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        simpa only [Nat.cast_add, Nat.cast_one] using
          ScalarRisk.sqrt_binomialNegativeMoment_split hn hβ hβ₁ (h + 1)
      _ ≤ _ := by
        apply mul_le_mul (le_max_left _ _) _ (by positivity) hc.le
        apply add_le_add
        · apply Real.rpow_le_rpow (by positivity) _ (by positivity)
          have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
          have hbase : 4 / (n * β) = (4*R) / n := by
            unfold β
            field_simp
          rw [hbase]
          exact div_le_div_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
        · apply le_of_eq
          unfold smoothingDecay β R
          congr 1
          ring
  calc
    _ ≤ (n : ℝ) * (Real.sqrt G * Real.sqrt (ScalarRisk.binomialNegativeMoment (n - 1) β (h + 1))) :=
      hD.trans_eq (by ring)
    _ ≤ (n : ℝ) * (C * ((C / n)^(((h : ℝ)+1)/2) + Real.exp (-smoothingDecay ε * n))) :=
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
    _ = _ := by ring

/-- For any fixed order k the feedback comparison has the n^((1-k)/2) rate. -/
theorem productMask_feedback_fixed_order_from_one_row {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n T : ℕ, 2 ≤ n → ∀ (q : MaskLaw T) (μ : Fin T → ℝ)
      (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1), PureLDP q.channel ε → Calibrated q.channel μ →
      (∀ I : Finset (Fin T), I.card ≤ k → q.moment I = ∏ t ∈ I, μ t) →
      (∀ (a : FeedbackRule n T) (i : Fin n) (r : Fin n → MaskLaw T),
        (∀ j, r j = q ∨ r j = productMask μ hμ) →
        TV (independentMaskTranscriptMass (Function.update r i q) a)
          (independentMaskTranscriptMass (Function.update r i (productMask μ hμ)) a) ≤
            Real.sqrt (smoothingEnergy n (1 / Real.exp ε) q (productMask μ hμ)) / 2) →
      Dfb q n ≤ C * (n : ℝ)^((1 - (k : ℝ)) / 2) := by
  let β := 1 / Real.exp ε
  let G := 2 * (Real.exp ε + Real.exp (Real.exp ε - 1))
  have hβ : 0 < β := by unfold β; positivity
  have hβ₁ : β ≤ 1 := (div_le_one (Real.exp_pos ε)).2 (Real.one_le_exp_iff.mpr hε.le)
  have hG : 0 < Real.sqrt G := by unfold G; positivity
  obtain ⟨A, hA, hA_bound⟩ := ScalarRisk.binomialNegativeMoment_fixed_order hβ hβ₁ k
  refine ⟨Real.sqrt G * A, mul_pos hG hA, ?_⟩
  intro n T hn q μ hμ hq hcal hm hstep
  have htail := productMask_feedback_le_negativeMoment (n := n) hε q hμ hq hcal hm hstep
  calc
    _ ≤ Real.sqrt G * ((n : ℝ) * Real.sqrt (ScalarRisk.binomialNegativeMoment (n - 1) β (k + 1))) :=
      htail.trans_eq (by ring)
    _ ≤ Real.sqrt G * (A * (n : ℝ)^((1 - (k : ℝ)) / 2)) :=
      mul_le_mul_of_nonneg_left (hA_bound n hn) hG.le
    _ = _ := by ring

end Paper
