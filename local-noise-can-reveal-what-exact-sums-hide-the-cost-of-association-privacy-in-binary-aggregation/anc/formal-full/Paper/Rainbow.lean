import Paper.ColorSwap
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false

namespace Paper

variable {T j : ℕ}

def Rainbow (c : Fin T → Fin j) (I : Finset (Fin T)) : Prop :=
  Function.Injective (fun t : I => c t.val)

noncomputable def rainbowEquiv (I : Finset (Fin T)) (hI : I.card = j) :
    {c : Fin T → Fin j // Rainbow c I} ≃
      ((I ≃ Fin j) × ({t : Fin T // t ∉ I} → Fin j)) where
  toFun c := ⟨Equiv.ofBijective (fun t : I => c.val t.val)
    ⟨c.property, c.property.surjective_of_finite
      (Fintype.equivOfCardEq (by simp [hI]))⟩, fun t => c.val t.val⟩
  invFun z := ⟨fun t => if ht : t ∈ I then z.1 ⟨t, ht⟩ else z.2 ⟨t, ht⟩, by
    intro t s hs
    have he : z.1 t = z.1 s := by simpa [t.property, s.property] using hs
    exact z.1.injective he⟩
  left_inv c := by
    apply Subtype.ext
    funext t
    by_cases ht : t ∈ I
    · simp only [ht, dite_true]
      rfl
    · simp [ht]
  right_inv z := by
    apply Prod.ext
    · ext t
      simp
    · funext t
      change (if ht : t.val ∈ I then z.1 ⟨t.val, ht⟩ else z.2 ⟨t.val, ht⟩) = z.2 t
      rw [dite_eq_right t.property]

open scoped Classical in
theorem rainbow_card (I : Finset (Fin T)) (hI : I.card = j) :
    (Finset.univ.filter (fun c : Fin T → Fin j => Rainbow c I)).card =
      j.factorial * j^(T-j) := by
  classical
  let e : I ≃ Fin j := Fintype.equivOfCardEq (by simp [hI])
  have he : Fintype.card (I ≃ Fin j) = j.factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr e (Equiv.refl (Fin j))), Fintype.card_perm,
      Fintype.card_fin]
  have hcmp : Fintype.card {t : Fin T // t ∉ I} = T - j := by
    rw [Fintype.card_subtype,
      show Finset.univ.filter (fun t : Fin T => t ∉ I) = Iᶜ from by ext t; simp]
    simpa [hI] using (Finset.card_compl I)
  rw [← Fintype.card_subtype, Fintype.card_congr (rainbowEquiv I hI),
    Fintype.card_prod, he, Fintype.card_fun, Fintype.card_fin, hcmp]

noncomputable def uniformColorMean (f : (Fin T → Fin j) → ℝ) : ℝ :=
  (∑ c, f c) / (j : ℝ)^T

open scoped Classical in
theorem uniformColorMean_rainbow {I : Finset (Fin T)} (hI : I.card = j) (hj : 0 < j) :
    uniformColorMean (fun c : Fin T → Fin j => if Rainbow c I then 1 else 0) =
      (j.factorial : ℝ) / (j : ℝ)^j := by
  have hjT : j ≤ T := by simpa [hI] using Finset.card_le_univ I
  have he : j + (T - j) = T := by omega
  have hjR : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  unfold uniformColorMean
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, rainbow_card I hI,
    Nat.cast_mul, Nat.cast_pow, show (j : ℝ)^T = (j : ℝ)^j * (j : ℝ)^(T-j) from by
      nth_rw 1 [← he]
      rw [pow_add]]
  field_simp

open scoped Classical in
theorem uniformColorMean_rainbow_sum (hj : 0 < j) (f : Finset (Fin T) → ℝ) :
    uniformColorMean (fun c : Fin T → Fin j =>
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin T))).filter (fun I => I.card = j),
        if Rainbow c I then f I else 0) =
      ((j.factorial : ℝ) / (j : ℝ)^j) *
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin T))).filter (fun I => I.card = j), f I := by
  classical
  let S := (Finset.univ : Finset (Finset (Fin T))).filter (fun I => I.card = j)
  unfold uniformColorMean
  rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  have he (c : Fin T → Fin j) :
      (if Rainbow c I then f I else 0) =
        (if Rainbow c I then (1 : ℝ) else 0) * f I := by split <;> simp
  simp only [he, ← Finset.sum_mul, mul_div_right_comm]
  exact congrArg (· * f I) (uniformColorMean_rainbow (Finset.mem_filter.mp hI).2 hj)

end Paper
