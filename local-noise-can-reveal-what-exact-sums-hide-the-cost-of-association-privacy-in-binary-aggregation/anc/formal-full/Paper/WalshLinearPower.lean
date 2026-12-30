import Paper.WalshAffine
import Mathlib.GroupTheory.Perm.Finite

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {j : ℕ}

theorem walshCoeff_zero_of_flipInvariant (f : Row j → ℝ) (I : Finset (Fin j)) {t : Fin j}
    (ht : t ∈ I) (h : ∀ b, f (ExactHiding.flip t b) = f b) :
    walshCoeff f I = 0 := by
  let e : Equiv.Perm (Row j) :=
    (show Function.Involutive (ExactHiding.flip t) by
      intro b
      funext z
      by_cases hz : z = t <;> simp [ExactHiding.flip, hz]).toPerm _
  have he := Fintype.sum_equiv e (fun b => -(f b * walshChar I b))
    (fun b => f b * walshChar I b) (fun b => by
      change _ = f (ExactHiding.flip t b) * walshChar I (ExactHiding.flip t b)
      rw [h, walshChar_flip_of_mem I b ht, mul_neg])
  unfold walshCoeff rawWalsh
  rw [Finset.sum_neg_distrib] at he
  rw [show (∑ b, f b * walshChar I b) = 0 by linarith, zero_div]

private theorem walshCoeff_color_monomial (a : Fin j → ℝ) (c : Fin j → Fin j) :
    walshCoeff (fun b : Row j => ∏ t, a (c t)*sign (b (c t))) Finset.univ =
      if Function.Surjective c then ∏ t, a t else 0 := by
  classical
  by_cases hc : Function.Surjective c
  · let e := Equiv.ofBijective c ⟨Finite.injective_iff_surjective.mpr hc,hc⟩
    have hf (b : Row j) : ∏ t, a (c t)*sign (b (c t)) =
        (∏ t, a t)*walshChar Finset.univ b :=
      (Fintype.prod_equiv e (fun t => a (c t)*sign (b (c t))) (fun t => a t*sign (b t))
        (fun _ => rfl)).trans (Finset.prod_mul_distrib)
    rw [show (fun b : Row j => ∏ t, a (c t)*sign (b (c t))) = _ from funext hf,
      walshCoeff_const_mul, walshCoeff_char]
    simp [hc]
  · rw [ite_eq_right hc]
    have hn : ∃ t, ∀ u, c u ≠ t := by
      by_contra! h
      exact hc h
    obtain ⟨t,ht⟩ := hn
    apply walshCoeff_zero_of_flipInvariant _ _ (Finset.mem_univ t)
    intro b
    apply Finset.prod_congr rfl
    intro u _
    simp [ExactHiding.flip, ht u]

private noncomputable def surjectiveFinEquiv (j : ℕ) :
    {f : Fin j → Fin j // Function.Surjective f} ≃ Equiv.Perm (Fin j) where
  toFun f := Equiv.ofBijective f.val ⟨Finite.injective_iff_surjective.mpr f.property, f.property⟩
  invFun e := ⟨e, e.surjective⟩
  left_inv _ := rfl
  right_inv _ := Equiv.ext (fun _ => rfl)

private theorem sum_surjective_fin_indicator (j : ℕ) (d : ℝ) :
    (∑ c : Fin j → Fin j, if Function.Surjective c then d else 0) =
      (j.factorial : ℝ)*d := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hC : ((Finset.univ : Finset (Fin j → Fin j)).filter Function.Surjective).card =
      Fintype.card {f : Fin j → Fin j // Function.Surjective f} :=
    (Fintype.card_subtype (fun f : Fin j → Fin j => Function.Surjective f)).symm
  rw [hC, Fintype.card_congr (surjectiveFinEquiv j), Fintype.card_perm, Fintype.card_fin]

/-- Only permutations of the colors survive the full Walsh coefficient of
the j-th power of a linear sign polynomial. -/
theorem walshCoeff_linear_pow_full (a : Fin j → ℝ) :
    walshCoeff (fun b : Row j => (∑ t, a t * sign (b t))^j) Finset.univ =
      (j.factorial : ℝ) * ∏ t, a t := by
  classical
  have h (b : Row j) : (∑ t, a t*sign (b t))^j =
      ∑ c : Fin j → Fin j, ∏ t, a (c t)*sign (b (c t)) := by
    calc
      _ = ∏ _t : Fin j, (∑ u, a u*sign (b u)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = _ := Fintype.prod_sum (fun (_t : Fin j) (u : Fin j) => a u*sign (b u))
  rw [show (fun b : Row j => (∑ t, a t*sign (b t))^j) = _ from funext h,
    walshCoeff_finset_sum]
  simp only [walshCoeff_color_monomial]
  exact sum_surjective_fin_indicator _ _

end Paper

