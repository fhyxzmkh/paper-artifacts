import Paper.LayerLaw
import Paper.Subcube
import Mathlib.Algebra.Polynomial.Coeff

set_option autoImplicit false
open Polynomial

namespace Paper

variable {T : ℕ}

noncomputable def layerPolynomial (T k : ℕ) : ℝ[X] :=
  (1 - X) ^ k * (1 + X) ^ (T - k)

theorem layerPolynomial_eq_product (u : Row T) :
    layerPolynomial T (layerIndex u).val = ∏ t, (1 + C (sign (u t)) * X) := by
  classical
  let J := negativeCoordinates u
  let S : Finset (Fin T) := Finset.univ
  let f (t : Fin T) : ℝ[X] := 1 + C (sign (u t)) * X
  have hJ : J ⊆ S := Finset.subset_univ _
  have hneg : ∏ t ∈ J, f t = (1 - X) ^ J.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro t ht
    have h : u t = false := (Finset.mem_filter.mp ht).2
    simp [f, sign, h, sub_eq_add_neg]
  have hcard : (S \ J).card = T - J.card := by
    rw [Finset.card_sdiff_of_subset hJ]
    simp [S]
  have hpos : ∏ t ∈ S \ J, f t = (1 + X) ^ (T - J.card) := by
    rw [← hcard, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro t ht
    have h : u t = true := by
      cases hu : u t
      · exact ((Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)).elim
      · rfl
    simp [f, sign, h]
  change (1 - X) ^ J.card * (1 + X) ^ (T - J.card) = ∏ t ∈ S, f t
  rw [← hneg, ← hpos, mul_comm, Finset.prod_sdiff hJ]

private theorem monomial_prod_char (I : Finset (Fin T)) (u : Row T) :
    (∏ t ∈ I, C (sign (u t)) * (X : ℝ[X])) = C (walshChar I u) * X ^ I.card := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, walshChar, map_prod]

theorem layerPolynomial_coeff_eq_walshSum (u : Row T) (j : ℕ) :
    (layerPolynomial T (layerIndex u).val).coeff j =
      ∑ I ∈ (Finset.univ : Finset (Fin T)).powersetCard j, walshChar I u := by
  classical
  rw [layerPolynomial_eq_product, Finset.prod_one_add, Finset.powersetCard_eq_filter]
  change (Polynomial.lcoeff ℝ j)
    (∑ I ∈ (Finset.univ : Finset (Fin T)).powerset, ∏ t ∈ I, C (sign (u t)) * X) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, monomial_prod_char, coeff_C_mul_X_pow, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro I _
  by_cases h : j = I.card
  · simp [h]
  · simp [h, Ne.symm h]

theorem layerMask_sumMoments (f : Fin (T + 1) → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hm : ∑ k, (T.choose k.val : ℝ) * f k = (2 : ℝ) ^ T) (j : ℕ) :
    ∑ I ∈ (Finset.univ : Finset (Fin T)).powersetCard j, (layerMask f hf hm).moment I =
      (∑ k : Fin (T + 1), (T.choose k.val : ℝ) * (f k * (layerPolynomial T k.val).coeff j)) /
        (2 : ℝ) ^ T := by
  classical
  calc
    _ = ∑ u : Row T, (layerMask f hf hm).weight u * (layerPolynomial T (layerIndex u).val).coeff j := by
      simp only [MaskLaw.moment, layerPolynomial_coeff_eq_walshSum, Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      simp only [layerMask, div_mul_eq_mul_div, ← Finset.sum_div]
      rw [sum_by_layers (fun k : Fin (T + 1) => f k * (layerPolynomial T k.val).coeff j)]

end Paper