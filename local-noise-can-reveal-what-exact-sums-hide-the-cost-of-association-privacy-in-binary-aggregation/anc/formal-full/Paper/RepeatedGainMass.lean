import Paper.CubeTail
import Paper.GainEnergy
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false

namespace Paper

variable {T j : ℕ}

private theorem sum_term_with_gain_collision (μ : Fin T → ℝ) {i l : Fin j} (hil : i ≠ l) :
    (∑ w : Fin j → Fin T, if w i = w l then ∏ t, μ (w t) else 0) =
      (∑ a, μ a ^ 2) * (∑ a, μ a) ^ (j - 2) := by
  classical
  let G (a : Fin T) (t : Fin j) (x : Fin T) :=
    if t = i ∨ t = l then (if x = a then μ x else 0) else μ x
  have hTerm (a : Fin T) (w : Fin j → Fin T) :
      (∏ t, G a t (w t)) = if w i = a ∧ w l = a then ∏ t, μ (w t) else 0 := by
    by_cases ha : w i = a ∧ w l = a
    · rw [ite_eq_left ha]
      apply Finset.prod_congr rfl
      intro t _
      rcases eq_or_ne t i with hti | hti
      · subst t
        simp [G, ha.1]
      · rcases eq_or_ne t l with htl | htl
        · subst t
          simp [G, ha.2]
        · simp [G, hti, htl]
    · rw [ite_eq_right ha]
      rcases not_and_or.1 ha with hi | hl
      · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [G, hi])
      · exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [G, hl])
  have hSum (w : Fin j → Fin T) :
      (if w i = w l then ∏ t, μ (w t) else 0) = ∑ a, ∏ t, G a t (w t) := by
    simp only [hTerm]
    by_cases h : w i = w l
    · rw [ite_eq_left h, Finset.sum_eq_single (w i)]
      · simp [h]
      · intro a _ ha
        simp [Ne.symm ha]
      · simp
    · rw [ite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro a _
      have ha : ¬(w i = a ∧ w l = a) := fun hp => h (hp.1.trans hp.2.symm)
      simp [ha]
  have hProd (a : Fin T) : (∏ t, ∑ x, G a t x) = μ a ^ 2 * (∑ x, μ x) ^ (j-2) := by
    let s : Finset (Fin j) := {i,l}
    let p (t : Fin j) : ℝ := ∑ x, G a t x
    have hpIn (t : Fin j) (ht : t ∈ s) : p t = μ a := by
      have h : t = i ∨ t = l := by simpa [s] using ht
      simp [p, G, h]
    have hpOut (t : Fin j) (ht : t ∉ s) : p t = ∑ x, μ x := by
      have h : ¬(t = i ∨ t = l) := by simpa [s] using ht
      simp [p, G, h]
    have hs : s.card = 2 := Finset.card_pair hil
    have hC : (Finset.univ \ s).card = j-2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), hs]
      simp
    change (∏ t, p t) = _
    rw [← Finset.prod_sdiff (Finset.subset_univ s)]
    have hu : (∏ t ∈ s, p t) = μ a ^ 2 := by
      calc
        _ = ∏ _t ∈ s, μ a := Finset.prod_congr rfl hpIn
        _ = _ := by rw [Finset.prod_const, hs]
    have hv : (∏ t ∈ Finset.univ \ s, p t) = (∑ x, μ x) ^ (j-2) := by
      calc
        _ = ∏ _t ∈ Finset.univ \ s, ∑ x, μ x := by
          apply Finset.prod_congr rfl
          intro t ht
          exact hpOut t (Finset.mem_sdiff.1 ht).2
        _ = _ := by rw [Finset.prod_const, hC]
    rw [hu, hv, mul_comm]
  simp_rw [hSum]
  rw [Finset.sum_comm]
  simp_rw [← Fintype.prod_sum, hProd, Finset.sum_mul]

noncomputable def normalizedRepeatedGainMass (μ : Fin T → ℝ) (j : ℕ) : ℝ :=
  (∑ w : Fin j → Fin T, if Function.Injective w then 0 else ∏ t, μ (w t)) /
    Real.sqrt (T : ℝ)^j

theorem normalizedRepeatedGainMass_nonneg (μ : Fin T → ℝ) (hμ : ∀ t, 0 ≤ μ t) (j : ℕ) :
    0 ≤ normalizedRepeatedGainMass μ j := by
  unfold normalizedRepeatedGainMass
  refine div_nonneg (Finset.sum_nonneg fun w _ => ?_) (pow_nonneg (Real.sqrt_nonneg _) _)
  split
  · exact le_rfl
  · exact Finset.prod_nonneg fun t _ => hμ (w t)

theorem normalizedRepeatedGainMass_le (μ : Fin T → ℝ) (hμ : ∀ t, 0 ≤ μ t) (j : ℕ) :
    normalizedRepeatedGainMass μ j ≤
      ((j.choose 2 : ℕ) : ℝ) * (∑ a, μ a ^ 2) * (∑ a, μ a) ^ (j - 2) / Real.sqrt (T : ℝ)^j := by
  classical
  let P := (Finset.univ : Finset (Fin j)).powersetCard 2
  let F (w : Fin j → Fin T) := ∏ t, μ (w t)
  let C (w : Fin j → Fin T) (s : Finset (Fin j)) : Prop :=
    ∃ i ∈ s, ∃ l ∈ s, i ≠ l ∧ w i = w l
  let W (w : Fin j → Fin T) (s : Finset (Fin j)) : ℝ := if C w s then F w else 0
  have hW (w : Fin j → Fin T) (s : Finset (Fin j)) : 0 ≤ W w s := by
    dsimp only [W, F]
    split
    · exact Finset.prod_nonneg fun t _ => hμ (w t)
    · exact le_rfl
  have hCover (w : Fin j → Fin T) :
      (if Function.Injective w then 0 else F w) ≤ ∑ s ∈ P, W w s := by
    by_cases h : Function.Injective w
    · rw [ite_eq_left h]
      exact Finset.sum_nonneg fun s _ => hW w s
    · rw [ite_eq_right h]
      obtain ⟨i,l,hil,heq⟩ : ∃ i l, i ≠ l ∧ w i = w l := by
        unfold Function.Injective at h
        push Not at h
        obtain ⟨i,l,heq,hil⟩ := h
        exact ⟨i,l,hil,heq⟩
      let s : Finset (Fin j) := {i,l}
      have hs : s ∈ P := Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, Finset.card_pair hil⟩
      have hc : C w s := ⟨i, by simp [s], l, by simp [s], hil, heq⟩
      have he : W w s = F w := ite_eq_left hc
      rw [← he]
      exact Finset.single_le_sum (fun t _ => hW w t) hs
  have hPair (s : Finset (Fin j)) (hs : s ∈ P) :
      (∑ w : Fin j → Fin T, W w s) = (∑ a, μ a ^ 2) * (∑ a, μ a) ^ (j - 2) := by
    have hc : s.card = 2 := (Finset.mem_powersetCard.1 hs).2
    obtain ⟨i,l,hil,rfl⟩ := Finset.card_eq_two.1 hc
    have he (w : Fin j → Fin T) : C w {i,l} ↔ w i = w l := by
      constructor
      · rintro ⟨a,ha,b,hb,hab,he⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact he
        · exact he.symm
        · exact (hab rfl).elim
      · intro h
        exact ⟨i, by simp, l, by simp, hil, h⟩
    simpa only [W, F, he] using sum_term_with_gain_collision μ hil
  unfold normalizedRepeatedGainMass
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Real.sqrt_nonneg _) _)
  calc
    _ ≤ ∑ w : Fin j → Fin T, ∑ s ∈ P, W w s := Finset.sum_le_sum fun w _ => hCover w
    _ = ∑ s ∈ P, ∑ w, W w s := Finset.sum_comm
    _ = ∑ _s ∈ P, (∑ a, μ a ^ 2) * (∑ a, μ a) ^ (j - 2) :=
      Finset.sum_congr rfl hPair
    _ = _ := by simp [P, Finset.card_powersetCard, nsmul_eq_mul, mul_assoc]

theorem normalizedRepeatedGainMass_one (μ : Fin T → ℝ) : normalizedRepeatedGainMass μ 1 = 0 := by
  classical
  have h (w : Fin 1 → Fin T) : Function.Injective w := fun _ _ _ => Subsingleton.elim _ _
  simp [normalizedRepeatedGainMass, h]

theorem normalizedGainPower_split (μ : Fin T → ℝ) (j : ℕ) :
    ((∑ a, μ a) / Real.sqrt (T : ℝ))^j =
      (∑ w : Fin j → Fin T, if Function.Injective w then ∏ t, μ (w t) else 0) /
        Real.sqrt (T : ℝ)^j + normalizedRepeatedGainMass μ j := by
  classical
  have hSum : (∑ a, μ a)^j = ∑ w : Fin j → Fin T, ∏ t, μ (w t) := by
    rw [← Fintype.prod_sum (fun (_ : Fin j) (a : Fin T) => μ a)]
    simp
  rw [div_pow, hSum, normalizedRepeatedGainMass, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  split <;> simp_all

theorem normalizedRepeatedGainMass_calibrated_le (Q : Channel T) (μ : Fin T → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hT : 0 < T) (hp : PureLDP Q ε) (hc : Calibrated Q μ) (j : ℕ) :
    normalizedRepeatedGainMass μ (j+2) ≤
      ((j+2).choose 2 : ℝ) * (Real.exp ε - 1) * (Real.sqrt (Real.exp ε - 1))^j / (T : ℝ) := by
  let s := Real.sqrt (T : ℝ)
  let K := Real.exp ε - 1
  have hK : 0 ≤ K := sub_nonneg.2 (Real.one_le_exp_iff.2 hε)
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  have hs : 0 < s := Real.sqrt_pos.2 ht
  have hs2 : s^2 = T := Real.sq_sqrt ht.le
  have hμ (t : Fin T) : 0 ≤ μ t := (hc t).1.le
  have hEnergy : (∑ a, μ a ^ 2) ≤ K := calibrated_gain_energy Q μ ε hp hc
  have hGain : (∑ a, μ a) ≤ Real.sqrt K * s :=
    (div_le_iff₀ hs).1 (normalized_total_gain_le Q μ ε hε hT hp hc)
  have hGain₀ : 0 ≤ ∑ a, μ a := Finset.sum_nonneg fun a _ => hμ a
  have h := normalizedRepeatedGainMass_le μ hμ (j+2)
  rw [show j+2-2 = j by omega] at h
  refine h.trans ?_
  change ((j+2).choose 2 : ℝ) * (∑ a, μ a^2) * (∑ a, μ a)^j / s^(j+2) ≤
    ((j+2).choose 2 : ℝ) * K * (Real.sqrt K)^j / (T : ℝ)
  calc
    _ ≤ ((j+2).choose 2 : ℝ) * K * (Real.sqrt K * s)^j / s^(j+2) := by
      gcongr
    _ = _ := by
      rw [mul_pow, pow_add, hs2]
      field_simp

end Paper
