import Paper.EvenWords
import Paper.CubeTail

set_option autoImplicit false

namespace Paper

variable {T k : ℕ}

noncomputable def fairSignMoment (T k : ℕ) : ℝ :=
  uniformMean (fun y : Row T => (normalizedSignSum y)^k)

def oddLetters (w : Fin k → Fin T) : Finset (Fin T) :=
  Finset.univ.filter (fun t => ¬ Even (wordMultiplicity w t))

theorem signWord_eq_walsh (w : Fin k → Fin T) (y : Row T) :
    (∏ i, sign (y (w i))) = walshChar (oddLetters w) y := by
  classical
  have hcard (t : Fin T) : (Finset.univ.filter (fun i : Fin k => w i = t)).card =
      wordMultiplicity w t := by
    rw [wordMultiplicity, ← Finset.sum_filter]
    simp
  have hp (t : Fin T) :
      sign (y t) ^ wordMultiplicity w t = if ¬ Even (wordMultiplicity w t) then sign (y t) else 1 := by
    have hsq : (sign (y t)) ^ 2 = 1 := by cases y t <;> norm_num [sign]
    let z := wordMultiplicity w t
    rcases Nat.even_or_odd z with he | ho
    · have hh : ¬ ¬ Even (wordMultiplicity w t) := not_not.mpr he
      obtain ⟨r, hr⟩ := he
      rw [ite_eq_right hh, show wordMultiplicity w t = 2 * r by unfold z at hr; omega,
        pow_mul, hsq, one_pow]
    · have hh : ¬ Even (wordMultiplicity w t) := Nat.not_even_iff_odd.mpr ho
      obtain ⟨r, hr⟩ := ho
      rw [ite_eq_left hh, show wordMultiplicity w t = 2*r+1 by unfold z at hr; omega,
        pow_succ, pow_mul, hsq, one_pow, one_mul]
  unfold walshChar oddLetters
  rw [← Finset.prod_fiberwise' Finset.univ w (fun t => sign (y t))]
  simp only [Finset.prod_const, hcard, hp, Finset.prod_filter]

theorem oddLetters_eq_empty_iff (w : Fin k → Fin T) :
    oddLetters w = ∅ ↔ ∀ t, Even (wordMultiplicity w t) := by
  classical
  simp only [oddLetters, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_not]

private theorem uniformMean_walsh (I : Finset (Fin T)) :
    uniformMean (walshChar I) = if I = ∅ then 1 else 0 := by
  classical
  have he := walshChar_orthogonal I (∅ : Finset (Fin T))
  have hc : (Fintype.card (Row T) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Row T) ≠ 0)
  have he' (y : Row T) : walshChar ∅ y = 1 := by simp [walshChar]
  unfold uniformMean
  simp only [he', mul_one] at he
  rw [he]
  by_cases h : I = ∅ <;> simp [h]

theorem fairSignMoment_eq_evenWords_card (_hT : 0 < T) (r : ℕ) :
    fairSignMoment T (2*r) = (Fintype.card (EvenWords T (2*r)) : ℝ) / (T : ℝ)^r := by
  classical
  let f (w : Fin (2*r) → Fin T) := walshChar (oddLetters w)
  have hp (y : Row T) : (∑ t, sign (y t))^(2*r) = ∑ w : Fin (2*r) → Fin T, f w y := by
    have he := Fintype.prod_sum (fun _ : Fin (2*r) => fun t => sign (y t))
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, signWord_eq_walsh, f] using he
  have hS : (Real.sqrt (T : ℝ))^(2*r) = (T : ℝ)^r := by
    rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  unfold fairSignMoment normalizedSignSum
  simp only [div_pow, hp, hS, uniformMean]
  rw [← Finset.sum_div, Finset.sum_comm, div_right_comm, Finset.sum_div]
  have he (w : Fin (2*r) → Fin T) :
      (∑ y, f w y) / (Fintype.card (Row T) : ℝ) =
        if ∀ t, Even (wordMultiplicity w t) then 1 else 0 := by
    exact (uniformMean_walsh (oddLetters w)).trans (by simp only [oddLetters_eq_empty_iff])
  simp only [he, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Fintype.card_subtype]

theorem fairSignMoment_even_step (hT : 0 < T) {r : ℕ} (hr : r ≤ T) :
    (1 - (r : ℝ) / T) * (2*(r : ℝ)+1) * fairSignMoment T (2*r) ≤
      fairSignMoment T (2*r+2) := by
  have hTR : 0 < (T : ℝ) := by exact_mod_cast hT
  rw [show 2*r+2 = 2*(r+1) by omega, fairSignMoment_eq_evenWords_card hT r,
    fairSignMoment_eq_evenWords_card hT (r+1)]
  have h : ((T : ℝ) - r) * (2 * (r : ℝ) + 1) * Fintype.card (EvenWords T (2*r)) ≤
      (Fintype.card (EvenWords T (2*(r+1))) : ℝ) := by
    have h := evenWords_card_step T r
    rw [show 2*r+2 = 2*(r+1) by omega] at h
    have hc : (((T-r) * (2*r+1) * Fintype.card (EvenWords T (2*r)) : ℕ) : ℝ) ≤
        (Fintype.card (EvenWords T (2*(r+1))) : ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub hr] at hc
    exact hc
  have he : (1 - (r : ℝ) / T) * (2*(r : ℝ)+1) *
        ((Fintype.card (EvenWords T (2*r)) : ℝ) / (T : ℝ)^r) =
      (((T : ℝ) - r) * (2 * (r : ℝ) + 1) * Fintype.card (EvenWords T (2*r))) / (T : ℝ)^(r+1) := by
    rw [pow_succ]
    field_simp
  rw [he]
  exact div_le_div_of_nonneg_right h (by positivity)

end Paper
