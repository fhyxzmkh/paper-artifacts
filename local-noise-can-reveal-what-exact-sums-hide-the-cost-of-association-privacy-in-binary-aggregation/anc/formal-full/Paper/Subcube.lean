import Paper.AverageMask

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

noncomputable def MaskLaw.moment (q : MaskLaw T) (I : Finset (Fin T)) : ℝ :=
  ∑ u, q.weight u * walshChar I u

theorem MaskLaw.walshCoeff_density (q : MaskLaw T) (I : Finset (Fin T)) :
    walshCoeff q.density I = q.moment I := by
  let c : ℝ := Fintype.card (Row T)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Row T) ≠ 0)
  simp only [walshCoeff, rawWalsh, MaskLaw.density, mul_assoc, ← Finset.mul_sum, MaskLaw.moment]
  exact mul_div_cancel_left₀ _ hc

@[simp] theorem MaskLaw.moment_empty (q : MaskLaw T) : q.moment ∅ = 1 := by
  simp [MaskLaw.moment, q.mass]

@[simp] theorem MaskLaw.moment_singleton (q : MaskLaw T) (t : Fin T) :
    q.moment {t} = q.gain t := by
  simp [MaskLaw.moment, MaskLaw.gain]

noncomputable def MaskLaw.cylinderMass (q : MaskLaw T) (I : Finset (Fin T)) (y : Row T) : ℝ :=
  open scoped Classical in
  ∑ u, if ExactHiding.agrees I u y then q.weight u else 0

private theorem agrees_indicator_prod (I : Finset (Fin T)) (u y : Row T) :
    open scoped Classical in
    (if ExactHiding.agrees I u y then (1 : ℝ) else 0) =
      ∏ t ∈ I, (1 + sign (u t) * sign (y t)) / 2 := by
  classical
  have hbit (t : Fin T) : (1 + sign (u t) * sign (y t)) / 2 =
      if u t = y t then 1 else 0 := by
    cases u t <;> cases y t <;> norm_num [sign]
  simp only [hbit]
  by_cases h : ExactHiding.agrees I u y
  · rw [ite_eq_left h]
    exact (Finset.prod_eq_one (fun t ht => ite_eq_left (h t ht))).symm
  · rw [ite_eq_right h]
    unfold ExactHiding.agrees at h
    push Not at h
    obtain ⟨t, ht, hneq⟩ := h
    exact (Finset.prod_eq_zero ht (ite_eq_right hneq)).symm

private theorem agrees_indicator_fourier (I : Finset (Fin T)) (u y : Row T) :
    open scoped Classical in
    (if ExactHiding.agrees I u y then (1 : ℝ) else 0) =
      (∑ J ∈ I.powerset, walshChar J u * walshChar J y) / 2 ^ I.card := by
  classical
  rw [agrees_indicator_prod, Finset.prod_div_distrib, Finset.prod_const, Finset.prod_one_add]
  simp [walshChar, Finset.prod_mul_distrib]

theorem MaskLaw.cylinderMass_eq_moments (q : MaskLaw T) (I : Finset (Fin T)) (y : Row T) :
    q.cylinderMass I y = (∑ J ∈ I.powerset, q.moment J * walshChar J y) / 2 ^ I.card := by
  classical
  calc
    _ = ∑ u, q.weight u * (if ExactHiding.agrees I u y then (1 : ℝ) else 0) := by
      simp [MaskLaw.cylinderMass, mul_ite]
    _ = _ := by
      simp only [agrees_indicator_fourier, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [← mul_assoc, ← Finset.sum_mul, MaskLaw.moment]

theorem MaskLaw.cylinderMass_eq_prod_of_moments (q : MaskLaw T) (I : Finset (Fin T)) (y : Row T)
    (h : ∀ J ∈ I.powerset, q.moment J = ∏ t ∈ J, q.gain t) :
    q.cylinderMass I y = ∏ t ∈ I, (1 + q.gain t * sign (y t)) / 2 := by
  rw [q.cylinderMass_eq_moments, Finset.prod_div_distrib, Finset.prod_const, Finset.prod_one_add]
  congr 1
  apply Finset.sum_congr rfl
  intro J hJ
  rw [h J hJ, walshChar, Finset.prod_mul_distrib]

end Paper