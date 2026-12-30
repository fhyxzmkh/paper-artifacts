import Paper.Hypercontractivity
import Paper.ColorSwap
import Mathlib.Data.Finset.SymmDiff

set_option autoImplicit false

namespace Paper

open scoped BigOperators symmDiff

variable {T : ℕ}

theorem walshChar_mul_symmDiff (I J : Finset (Fin T)) (y : Row T) :
    walshChar I y * walshChar J y = walshChar (I ∆ J) y := by
  classical
  have h (K : Finset (Fin T)) : walshChar K y =
      ∏ t, (if t ∈ K then sign (y t) else 1) := by
    rw [← Finset.prod_filter]
    simp [walshChar]
  rw [h, h, h, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  by_cases hi : t ∈ I <;> by_cases hj : t ∈ J <;> cases hy : y t <;>
    norm_num [Finset.mem_symmDiff, hi, hj, hy, sign]

theorem walshCoeff_finset_sum {α : Type*} (s : Finset α) (f : α → Row T → ℝ)
    (I : Finset (Fin T)) :
    walshCoeff (fun y => ∑ a ∈ s, f a y) I = ∑ a ∈ s, walshCoeff (f a) I := by
  simp only [walshCoeff, rawWalsh, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]

theorem walshCoeff_const_mul (c : ℝ) (f : Row T → ℝ) (I : Finset (Fin T)) :
    walshCoeff (fun y => c*f y) I = c*walshCoeff f I := by
  simp only [walshCoeff, rawWalsh, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

theorem walshCoeff_char (I J : Finset (Fin T)) :
    walshCoeff (walshChar I) J = if I = J then 1 else 0 := by
  simp [walshCoeff, rawWalsh, walshChar_orthogonal, ite_div]

theorem hasWalshDegree_const (c : ℝ) : HasWalshDegree (fun _ : Row T => c) 0 := by
  intro I hI
  have hne : (∅ : Finset (Fin T)) ≠ I := by
    intro he
    rw [← he, Finset.card_empty] at hI
    omega
  have h := walshCoeff_const_mul c (walshChar ∅) I
  simpa [walshCoeff_char, hne, walshChar_empty] using h

theorem hasWalshDegree_mul {f g : Row T → ℝ} {h k : ℕ}
    (hf : HasWalshDegree f h) (hg : HasWalshDegree g k) :
    HasWalshDegree (fun y => f y*g y) (h+k) := by
  intro I hI
  have hexp (y : Row T) : f y*g y =
      ∑ A : Finset (Fin T), ∑ B : Finset (Fin T),
        (walshCoeff f A*walshCoeff g B)*walshChar (A ∆ B) y := by
    rw [← walsh_inversion f y, ← walsh_inversion g y, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro A _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B _
    rw [← walshChar_mul_symmDiff]
    ring
  rw [show (fun y => f y*g y) = _ from funext hexp]
  simp only [walshCoeff_finset_sum, walshCoeff_const_mul, walshCoeff_char]
  apply Finset.sum_eq_zero
  intro A _
  apply Finset.sum_eq_zero
  intro B _
  by_cases ha : h < A.card
  · simp [hf A ha]
  by_cases hb : k < B.card
  · simp [hg B hb]
  have hne : A ∆ B ≠ I := by
    intro he
    have hcard : (A ∆ B).card ≤ A.card + B.card :=
      (Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le A B)
    rw [he] at hcard
    omega
  simp [hne]

theorem hasWalshDegree_prod_affine {α : Type*} (s : Finset α) (f : α → Row T → ℝ)
    (hf : ∀ i ∈ s, HasWalshDegree (f i) 1) :
    HasWalshDegree (fun y => ∏ i ∈ s, f i y) s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasWalshDegree_const (T := T) 1)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    rw [add_comm]
    exact hasWalshDegree_mul (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

noncomputable def walshAffine (f : Row T → ℝ) (y : Row T) : ℝ :=
  ∑ I : Finset (Fin T), (if I.card ≤ 1 then walshCoeff f I else 0) * walshChar I y

theorem walshAffine_hasWalshDegree (f : Row T → ℝ) :
    HasWalshDegree (walshAffine f) 1 := by
  apply (hasWalshDegree_iff_polynomial _ _).2
  exact ⟨_, fun I hi => ite_eq_right (not_le.mpr hi), fun _ => rfl⟩

theorem walshAffine_eq_of_degree (f : Row T → ℝ) (hf : HasWalshDegree f 1) :
    walshAffine f = f := by
  funext y
  unfold walshAffine
  rw [← walsh_inversion f y]
  apply Finset.sum_congr rfl
  intro I _
  by_cases hi : I.card ≤ 1
  · simp [hi]
  · simp [hi, hf I (lt_of_not_ge hi)]

theorem abs_walshCoeff_le_of_abs_le (f : Row T → ℝ) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (I : Finset (Fin T)) : |walshCoeff f I| ≤ B := by
  have hcard : 0 < (Fintype.card (Row T) : ℝ) := by rw [cube_card]; positivity
  rw [walshCoeff, rawWalsh, abs_div, abs_of_pos hcard]
  apply (div_le_iff₀ hcard).2
  calc
    _ ≤ ∑ y, |f y * walshChar I y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Row T, B := Finset.sum_le_sum (fun y _ =>
      by simpa only [abs_mul, walshChar_abs, mul_one] using hB y)
    _ = _ := by simp [mul_comm]

theorem walshAffine_sub_bound (f : Row T → ℝ) {e : ℝ} (he : 0 ≤ e)
    (hf : ∀ I, 2 ≤ I.card → |walshCoeff f I| ≤ e) (y : Row T) :
    |f y-walshAffine f y| ≤ (2 : ℝ)^T * e := by
  rw [← walsh_inversion f y, walshAffine, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ I : Finset (Fin T), |walshCoeff f I*walshChar I y-
        (if I.card ≤ 1 then walshCoeff f I else 0)*walshChar I y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _I : Finset (Fin T), e := by
      apply Finset.sum_le_sum
      intro I _
      by_cases hi : I.card ≤ 1
      · simp [hi,he]
      · simpa only [ite_eq_right hi, zero_mul, sub_zero, abs_mul, walshChar_abs, mul_one]
          using hf I (by omega)
    _ = _ := by simp [Fintype.card_finset, Fintype.card_fin, Nat.cast_pow]

theorem walshAffine_eq_const_add_linear (f : Row T → ℝ) (y : Row T) :
    walshAffine f y = walshCoeff f ∅ + ∑ t : Fin T, walshCoeff f {t}*sign (y t) := by
  classical
  have he : (Finset.univ.filter fun I : Finset (Fin T) => I.card ≤ 1) =
      insert ∅ ((Finset.univ : Finset (Fin T)).image fun t => ({t} : Finset (Fin T))) := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hi
      by_cases h : I.card = 0
      · exact Or.inl (Finset.card_eq_zero.mp h)
      · obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (show I.card = 1 by omega)
        exact Or.inr ⟨t,ht.symm⟩
    · rintro (rfl | ⟨_,rfl⟩) <;> simp
  have hn : (∅ : Finset (Fin T)) ∉
      (Finset.univ : Finset (Fin T)).image (fun t => ({t} : Finset (Fin T))) := by simp
  unfold walshAffine
  rw [← show (∑ I : Finset (Fin T), if I.card ≤ 1 then walshCoeff f I*walshChar I y else 0) =
      ∑ I : Finset (Fin T), (if I.card ≤ 1 then walshCoeff f I else 0)*walshChar I y from by
        simp only [ite_mul, zero_mul]]
  rw [← Finset.sum_filter, he, Finset.sum_insert hn, Finset.sum_image (fun _ _ _ _ h =>
    Finset.singleton_injective h), walshChar_empty, mul_one]
  simp only [walshChar_singleton]

theorem walshAffine_abs_le (f : Row T → ℝ) {B : ℝ} (hB : ∀ y, |f y| ≤ B) (y : Row T) :
    |walshAffine f y| ≤ ((T : ℝ)+1)*B := by
  rw [walshAffine_eq_const_add_linear]
  calc
    _ ≤ |walshCoeff f ∅| + |∑ t : Fin T, walshCoeff f {t}*sign (y t)| := abs_add_le _ _
    _ ≤ B + ∑ _ : Fin T, B := add_le_add (abs_walshCoeff_le_of_abs_le f hB _)
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun t _ => by
        simpa only [← walshChar_singleton t y, abs_mul, walshChar_abs, mul_one] using
          (abs_walshCoeff_le_of_abs_le f hB {t}))))
    _ = _ := by simp [add_mul, add_comm]

end Paper

