import Paper.PositiveDensitySmoothing

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

noncomputable def quadraticGapEnergy (q p : MaskLaw T) : ℝ :=
  ∑ I ∈ (Finset.univ : Finset (Finset (Fin T))).filter (fun I => I.card = 2), (walshGap q p I)^2

theorem smoothingEnergy_le_quadratic_add_tail (q p : MaskLaw T) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ I : Finset (Fin T), I.card = 1 → walshGap q p I = 0) :
    smoothingEnergy n β q p ≤ quadraticGapEnergy q p * ScalarRisk.binomialNegativeMoment (n - 1) β 2 +
      (∑ I, (walshGap q p I)^2) * ScalarRisk.binomialNegativeMoment (n - 1) β 3 := by
  classical
  let S := (Finset.univ : Finset (Finset (Fin T))).erase ∅
  let A := (Finset.univ : Finset (Finset (Fin T))).filter (fun I => I.card = 2)
  let B := S.filter (fun I => I.card ≠ 2)
  let v₂ := ScalarRisk.binomialNegativeMoment (n - 1) β 2
  let v₃ := ScalarRisk.binomialNegativeMoment (n - 1) β 3
  let e (I : Finset (Fin T)) := (walshGap q p I)^2
  let f (I : Finset (Fin T)) := e I * ScalarRisk.binomialNegativeMoment (n - 1) β I.card
  have hA : S.filter (fun I => I.card = 2) = A := by
    ext I
    by_cases hI : I = ∅ <;> simp [S, A, hI]
  have hmain : smoothingEnergy n β q p = (∑ I ∈ A, f I) + ∑ I ∈ B, f I := by
    unfold smoothingEnergy
    rw [← hA]
    exact (Finset.sum_filter_add_sum_filter_not S (fun I => I.card = 2) f).symm
  have heq : (∑ I ∈ A, f I) = quadraticGapEnergy q p * v₂ := by
    rw [quadraticGapEnergy, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro I hI
    unfold f
    rw [(Finset.mem_filter.mp hI).2]
  have htail : (∑ I ∈ B, f I) ≤ (∑ I, e I) * v₃ := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ I ∈ B, e I * v₃ := by
        apply Finset.sum_le_sum
        intro I hI
        have hc₁ : 0 < I.card := Finset.card_pos.mpr
          (Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hI).1).1)
        rcases eq_or_ne I.card 1 with hc | hc
        · simp [f, e, hm I hc]
        · have hc₃ : 3 ≤ I.card := by have := (Finset.mem_filter.mp hI).2; omega
          exact mul_le_mul_of_nonneg_left (binomialNegativeMoment_antitone (n - 1) hβ hc₃)
            (sq_nonneg _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun I _ _ => mul_nonneg (sq_nonneg _) (ScalarRisk.binomialNegativeMoment_nonneg _ _ hβ))
  rw [hmain, heq]
  exact add_le_add_right htail _

/-- The second-degree part contributes its own norm; orders at least three contribute
the density norm times the inverse square root of the user count. -/
theorem vectorSum_smoothing_quadratic (β : ℝ) (hβ : 0 < β) (hβ' : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ {T : ℕ} (q p : MaskLaw T),
      (∀ u, β ≤ q.density u) → (∀ u, β ≤ p.density u) →
      (∀ I : Finset (Fin T), I.card = 1 → walshGap q p I = 0) →
      TV (pushMass counts (fun u : Matrix n T => ∏ j, q.weight (u j)))
        (pushMass counts (fun u : Matrix n T => ∏ j, p.weight (u j))) ≤
        C * (Real.sqrt (quadraticGapEnergy q p) +
          Real.sqrt (uniformMean (fun u => (q.density u - p.density u)^2)) / Real.sqrt n) := by
  obtain ⟨C₂, hC₂, h₂⟩ := ScalarRisk.binomialNegativeMoment_fixed_order hβ hβ'.le 1
  obtain ⟨C₃, hC₃, h₃⟩ := ScalarRisk.binomialNegativeMoment_fixed_order hβ hβ'.le 2
  refine ⟨max C₂ C₃, hC₂.trans_le (le_max_left _ _), ?_⟩
  intro n hn T q p hq hp hm
  have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hC : 0 ≤ max C₂ C₃ := (hC₂.trans_le (le_max_left _ _)).le
  let v (k : ℕ) := ScalarRisk.binomialNegativeMoment (n - 1) β k
  let Q := quadraticGapEnergy q p
  let D := uniformMean (fun u => (q.density u - p.density u)^2)
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD : 0 ≤ D := by
    unfold D uniformMean
    positivity
  have hv (k : ℕ) : 0 ≤ v k :=
    ScalarRisk.binomialNegativeMoment_nonneg _ _ ⟨hβ.le, hβ'.le⟩
  have h2 : (n : ℝ) * Real.sqrt (v 2) ≤ C₂ := by simpa [v] using h₂ n hn
  have h3 : (n : ℝ) * Real.sqrt (v 3) ≤ C₃ / Real.sqrt n := by
    have ha := h₃ n hn
    norm_num at ha
    rw [Real.rpow_neg hn₀, ← Real.sqrt_eq_rpow,
      ← div_eq_mul_inv] at ha
    exact ha
  have he := smoothingEnergy_le_quadratic_add_tail (n := n) q p ⟨hβ.le, hβ'.le⟩ hm
  rw [show (∑ I, (walshGap q p I)^2) = D from walsh_parseval (fun u => q.density u - p.density u)] at he
  have hs (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt (add_nonneg ha hb), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  refine (vectorSum_smoothing_of_density_lower q p hβ.le hβ' hq hp).trans ?_
  calc
    _ ≤ (n / 2 : ℝ) * Real.sqrt (Q * v 2 + D * v 3) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (by positivity)
    _ ≤ (n / 2 : ℝ) * (Real.sqrt (Q * v 2) + Real.sqrt (D * v 3)) :=
      mul_le_mul_of_nonneg_left
        (hs _ _ (mul_nonneg hQ (hv 2)) (mul_nonneg hD (hv 3))) (by positivity)
    _ = (Real.sqrt Q * ((n : ℝ) * Real.sqrt (v 2)) +
        Real.sqrt D * ((n : ℝ) * Real.sqrt (v 3))) / 2 := by
      rw [Real.sqrt_mul hQ, Real.sqrt_mul hD]
      ring
    _ ≤ (Real.sqrt Q * C₂ + Real.sqrt D * (C₃ / Real.sqrt n)) / 2 :=
      div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))) (by norm_num)
    _ ≤ max C₂ C₃ * (Real.sqrt Q + Real.sqrt D / Real.sqrt n) := by
      rw [mul_add]
      have hf : Real.sqrt Q * C₂ ≤ max C₂ C₃ * Real.sqrt Q := by
        rw [mul_comm (Real.sqrt Q) C₂]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      have hg : Real.sqrt D * (C₃ / Real.sqrt n) ≤ max C₂ C₃ * (Real.sqrt D / Real.sqrt n) := by
        rw [← mul_div_assoc, mul_comm (Real.sqrt D) C₃, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _)
          (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      exact (div_le_div_of_nonneg_right (add_le_add hf hg) (by norm_num : (0 : ℝ) ≤ 2)).trans
        (div_le_self (add_nonneg (mul_nonneg hC (Real.sqrt_nonneg Q))
          (mul_nonneg hC (div_nonneg (Real.sqrt_nonneg D) (Real.sqrt_nonneg _)))) (by norm_num))

end Paper
