import Paper.FairAuxiliary

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

noncomputable def auxiliaryBitWeight (β : ℝ) (r : Bool → ℝ) : Option Bool → ℝ
  | none => β
  | some v => (1 - β) * r v

theorem auxiliaryBitWeight_sum (β : ℝ) (r : Bool → ℝ) (hr : ∑ v, r v = 1) :
    ∑ a, auxiliaryBitWeight β r a = 1 := by
  rw [Fintype.sum_option]
  simp only [auxiliaryBitWeight, ← Finset.mul_sum, hr, mul_one]
  ring

theorem auxiliaryBitWeight_nonneg (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (r : Bool → ℝ) (hr : ∀ v, 0 ≤ r v) (a : Option Bool) : 0 ≤ auxiliaryBitWeight β r a := by
  cases a with
  | none => exact hβ.1
  | some v => exact mul_nonneg (sub_nonneg.2 hβ.2) (hr v)

theorem auxiliaryBitWeight_completion (β : ℝ) (r : Bool → ℝ) (b : Bool) :
    ∑ a, auxiliaryBitWeight β r a * completionBitMass a b = β / 2 + (1 - β) * r b := by
  rw [Fintype.sum_option]
  cases b <;> simp [auxiliaryBitWeight, completionBitMass, ← div_eq_mul_inv]

theorem product_bit_mixture_has_fairAux (q : MaskLaw T) (β : ℝ)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (r : Fin T → Bool → ℝ)
    (hr : ∀ t b, 0 ≤ r t b) (hrm : ∀ t, ∑ b, r t b = 1)
    (h : ∀ u, q.weight u = ∏ t, (β / 2 + (1 - β) * r t (u t))) :
    Nonempty (FairAuxOf q β) := by
  classical
  let w (a : ResidualRow T) : ℝ := ∏ t, auxiliaryBitWeight β (r t) (a t)
  refine ⟨⟨w, ?_, ?_, ?_, ?_⟩⟩
  · intro a
    exact Finset.prod_nonneg fun t _ => auxiliaryBitWeight_nonneg β hβ (r t) (hr t) (a t)
  · unfold w
    rw [← Fintype.prod_sum]
    simp only [auxiliaryBitWeight_sum β _ (hrm _), Finset.prod_const_one]
  · intro t
    let f (j : Fin T) (a : Option Bool) := if j = t then
      (if a = none then auxiliaryBitWeight β (r j) a else 0) else auxiliaryBitWeight β (r j) a
    have he (a : ResidualRow T) : (if a t = none then w a else 0) = ∏ j, f j (a j) := by
      by_cases ha : a t = none
      · rw [ite_eq_left ha]
        apply Finset.prod_congr rfl
        intro j _
        by_cases hj : j = t
        · subst j
          simp [f, ha]
        · simp [f, hj]
      · rw [ite_eq_right ha]
        exact (Finset.prod_eq_zero (Finset.mem_univ t) (by simp [f, ha])).symm
    simp only [he]
    rw [← Fintype.prod_sum]
    have ht (j : Fin T) (hj : j ∈ Finset.univ) (hne : j ≠ t) : ∑ a, f j a = 1 := by
      simp [f, hne, auxiliaryBitWeight_sum β _ (hrm j)]
    rw [Finset.prod_eq_single t ht (fun hn => (hn (Finset.mem_univ t)).elim)]
    simp [f, auxiliaryBitWeight]
  · intro u
    simp only [w, completionRowMass, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun t a => auxiliaryBitWeight β (r t) a * completionBitMass a (u t))]
    simp only [auxiliaryBitWeight_completion, h]

theorem productMask_has_fairAux (q : MaskLaw T) (ε : ℝ) (hε : 0 < ε) (hPriv : PureLDP q.channel ε)
    (μ : Fin T → ℝ) (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1) (hGain : ∀ t, q.gain t = μ t) :
    Nonempty (FairAuxOf (productMask μ hμ) (1 / Real.exp ε)) := by
  let β := 1 / Real.exp ε
  have hβ : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity,
    (div_le_one (Real.exp_pos ε)).2 (Real.one_le_exp_iff.2 hε.le)⟩
  have hβ' : β < 1 := (div_lt_one (Real.exp_pos ε)).2 (Real.one_lt_exp_iff.2 hε)
  have hf (t : Fin T) : |μ t| ≤ 1 - β := by
    rw [← hGain t]
    exact mask_gain_le_one_sub_fair q ε hε hPriv t
  choose r hr hrm hrec using fun t => productBit_fair_mixture (μ t) β hβ' (hf t)
  refine product_bit_mixture_has_fairAux _ β hβ r hr hrm ?_
  intro u
  change (∏ t, if u t = true then truthProb (μ t) else 1 - truthProb (μ t)) =
    ∏ t, (β / 2 + (1 - β) * r t (u t))
  exact Finset.prod_congr rfl fun t _ => hrec t (u t)

end Paper