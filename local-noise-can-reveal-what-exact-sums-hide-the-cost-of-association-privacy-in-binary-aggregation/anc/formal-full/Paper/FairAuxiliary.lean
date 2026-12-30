import Paper.FairMixture
import Paper.TotalVariation

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

abbrev ResidualRow (T : ℕ) := Fin T → Option Bool

noncomputable def completionBitMass (s : Option Bool) (b : Bool) : ℝ :=
  match s with
  | none => 1 / 2
  | some v => if b = v then 1 else 0

noncomputable def completionRowMass (a : ResidualRow T) (u : Row T) : ℝ :=
  ∏ t, completionBitMass (a t) (u t)

theorem completionBitMass_nonneg (s : Option Bool) (b : Bool) :
    0 ≤ completionBitMass s b := by
  cases s with
  | none => norm_num [completionBitMass]
  | some v => change 0 ≤ if b = v then (1 : ℝ) else 0; split <;> norm_num

@[simp] theorem completionBitMass_sum (s : Option Bool) : ∑ b, completionBitMass s b = 1 := by
  cases s with
  | none => simp [completionBitMass]
  | some v => cases v <;> simp [completionBitMass]

theorem completionRowMass_sum (a : ResidualRow T) : ∑ u, completionRowMass a u = 1 := by
  unfold completionRowMass
  rw [← Fintype.prod_sum]
  simp only [completionBitMass_sum, Finset.prod_const_one]

structure FairAuxOf (q : MaskLaw T) (β : ℝ) where
  weight : ResidualRow T → ℝ
  nonneg : ∀ a, 0 ≤ weight a
  normalized : ∑ a, weight a = 1
  marginal : ∀ t, ∑ a, (if a t = none then weight a else 0) = β
  recovers : ∀ u, ∑ a, weight a * completionRowMass a u = q.weight u

private def allFair (T : ℕ) : ResidualRow T := fun _ => none
private def allFixed (u : Row T) : ResidualRow T := fun t => some (u t)

private theorem completionRowMass_allFair (u : Row T) :
    completionRowMass (allFair T) u = (uniformMask T).weight u := by
  simp [completionRowMass, allFair, completionBitMass, uniformMask]

private theorem completionRowMass_allFixed (v u : Row T) :
    completionRowMass (allFixed v) u = if u = v then 1 else 0 := by
  classical
  by_cases h : u = v
  · subst v
    simp [completionRowMass, allFixed, completionBitMass]
  · have he : ∃ t, u t ≠ v t := by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨t, ht⟩ := he
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)

private noncomputable def entireRowAuxWeight (r : MaskLaw T) (β : ℝ) (a : ResidualRow T) : ℝ :=
  (if a = allFair T then β else 0) +
    (1 - β) * pushMass allFixed r.weight a

theorem uniform_row_mixture_has_fairAux (q r : MaskLaw T) (β : ℝ)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ u, q.weight u = β * (uniformMask T).weight u + (1 - β) * r.weight u) :
    Nonempty (FairAuxOf q β) := by
  classical
  refine ⟨⟨entireRowAuxWeight r β, ?_, ?_, ?_, ?_⟩⟩
  · intro a
    apply add_nonneg (by split <;> simp [hβ.1])
    refine mul_nonneg (sub_nonneg.2 hβ.2) ?_
    exact Finset.sum_nonneg fun v _ => by split <;> simp [r.nonneg]
  · have hsum : ∑ a, pushMass allFixed r.weight a = 1 := by
      unfold pushMass
      rw [Finset.sum_comm]
      have he (v : Row T) : (∑ a : ResidualRow T, if allFixed v = a then r.weight v else 0) = r.weight v := by simp
      calc
        _ = ∑ v, r.weight v := by
          apply Finset.sum_congr rfl
          intro v _
          convert he v using 1
          apply Finset.sum_congr rfl
          intro a _
          by_cases hEq : allFixed v = a <;> simp [hEq]
        _ = 1 := r.mass
    simp only [entireRowAuxWeight, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  · intro t
    have hz (a : ResidualRow T) (ha : a t = none) : pushMass allFixed r.weight a = 0 := by
      unfold pushMass
      apply Finset.sum_eq_zero
      intro v _
      have hv : allFixed v ≠ a := by
        intro he
        have hh := congrFun he t
        rw [ha] at hh
        change some (v t) = none at hh
        simp at hh
      exact ite_eq_right hv
    have ha (a : ResidualRow T) : (if a t = none then entireRowAuxWeight r β a else 0) =
        if a = allFair T then β else 0 := by
      by_cases hab : a t = none
      · simp only [hab, ite_true, entireRowAuxWeight, hz a hab, mul_zero, add_zero]
      · have hne : a ≠ allFair T := fun he => hab (he ▸ rfl)
        simp [hab, hne]
    calc
      _ = ∑ a : ResidualRow T, if a = allFair T then β else 0 :=
        Finset.sum_congr rfl fun a _ => ha a
      _ = β := by simp
  · intro u
    unfold entireRowAuxWeight pushMass
    simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      completionRowMass_allFair, completionRowMass_allFixed, mul_ite, mul_one, mul_zero]
    exact (h u).symm

end Paper