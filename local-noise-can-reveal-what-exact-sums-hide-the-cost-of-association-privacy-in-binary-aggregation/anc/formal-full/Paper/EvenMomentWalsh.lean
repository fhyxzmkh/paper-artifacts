import Paper.EvenMoments
import Paper.SymmetricConstruction

set_option autoImplicit false

namespace Paper

variable {T k : ℕ}

/-- Repeat a word in two consecutive halves, giving an even word of twice the length. -/
def doubleWord (w : Fin k → Fin T) : EvenWords T (k+k) :=
  ⟨Fin.addCases w w, fun t => by
    have he : wordMultiplicity (Fin.addCases w w) t = wordMultiplicity w t + wordMultiplicity w t := by
      unfold wordMultiplicity
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
    rw [he]
    exact ⟨wordMultiplicity w t, rfl⟩⟩

theorem doubleWord_injective (T k : ℕ) : Function.Injective (@doubleWord T k) := by
  intro w v h
  funext i
  have he := congrFun (congrArg Subtype.val h) (Fin.castAdd k i)
  simpa only [doubleWord, Fin.addCases_left] using he

theorem fairSignMoment_even_ge_one (hT : 0 < T) (r : ℕ) : 1 ≤ fairSignMoment T (2*r) := by
  have hf := Fintype.card_le_of_injective _ (doubleWord_injective T r)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← two_mul] at hf
  have hTR : 0 < (T : ℝ) := by exact_mod_cast hT
  rw [fairSignMoment_eq_evenWords_card hT, le_div_iff₀ (pow_pos hTR _), one_mul]
  exact_mod_cast hf

theorem normalizedSignSum_pow_walsh (y : Row T) (k : ℕ) :
    (normalizedSignSum y)^k =
      (∑ w : Fin k → Fin T, walshChar (oddLetters w) y) / (Real.sqrt T)^k := by
  have he := Fintype.prod_sum (fun _ : Fin k => fun t => sign (y t))
  rw [normalizedSignSum, div_pow]
  congr 1
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, signWord_eq_walsh] using he

theorem normalizedSignSum_pow_walshCoeff (k : ℕ) (I : Finset (Fin T)) :
    walshCoeff (fun y : Row T => (normalizedSignSum y)^k) I =
      (Fintype.card {w : Fin k → Fin T // oddLetters w = I} : ℝ) / (Real.sqrt T)^k := by
  classical
  unfold walshCoeff rawWalsh
  simp only [normalizedSignSum_pow_walsh, div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [walshChar_orthogonal, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Fintype.card_subtype]
  have hcard : (Fintype.card (Row T) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Row T) ≠ 0)
  field_simp

theorem normalizedSignSum_pow_walshCoeff_nonneg (k : ℕ) (I : Finset (Fin T)) :
    0 ≤ walshCoeff (fun y : Row T => (normalizedSignSum y)^k) I := by
  rw [normalizedSignSum_pow_walshCoeff]
  positivity

end Paper
