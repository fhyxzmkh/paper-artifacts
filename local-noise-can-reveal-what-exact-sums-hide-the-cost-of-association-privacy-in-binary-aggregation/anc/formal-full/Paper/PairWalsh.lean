import Paper.EvenMomentWalsh

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

theorem pairProductSum_double {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    2 * (∑ I ∈ s.powersetCard 2, ∏ t ∈ I, f t) =
      (∑ t ∈ s, f t)^2 - ∑ t ∈ s, (f t)^2 := by
  induction s using Finset.induction_on with
  | empty => simp [show (∅ : Finset α).powersetCard 2 = ∅ by exact Finset.powersetCard_eq_empty.mpr (by simp)]
  | insert a s ha ih =>
    have hd : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert a)) := by
      rw [Finset.disjoint_left]
      intro I hi hi'
      obtain ⟨J, _, hJ⟩ := Finset.mem_image.mp hi'
      have hI := (Finset.mem_powersetCard.mp hi).1
      have hm : a ∈ I := hJ ▸ Finset.mem_insert_self _ _
      exact ha (hI hm)
    have hinj : Set.InjOn (insert a) (↑(s.powersetCard 1) : Set (Finset α)) := by
      intro U hU V hV he
      have hua : a ∉ U := fun ht => ha ((Finset.mem_powersetCard.mp hU).1 ht)
      have hva : a ∉ V := fun ht => ha ((Finset.mem_powersetCard.mp hV).1 ht)
      simpa only [Finset.erase_insert hua, Finset.erase_insert hva] using congrArg (fun W => W.erase a) he
    have hsingle :
        ∑ I ∈ s.powersetCard 1, ∏ t ∈ insert a I, f t = f a * ∑ t ∈ s, f t := by
      rw [Finset.powersetCard_one, Finset.sum_map, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      have hne : a ≠ t := fun he => ha (he ▸ ht)
      change (∏ i ∈ insert a ({t} : Finset α), f i) = f a * f t
      rw [Finset.prod_insert (show a ∉ ({t} : Finset α) by simpa using hne), Finset.prod_singleton]
    rw [Finset.powersetCard_succ_insert ha 1, Finset.sum_union hd, Finset.sum_image hinj,
      hsingle, Finset.sum_insert ha, Finset.sum_insert ha]
    linear_combination ih

theorem twoLetterWalsh_sum (y : Row T) (hT : 0 < T) :
    ∑ I ∈ (Finset.univ : Finset (Fin T)).powersetCard 2, walshChar I y =
      (T : ℝ) / 2 * ((normalizedSignSum y)^2 - 1) := by
  have hsgn (t : Fin T) : (sign (y t))^2 = 1 := by cases y t <;> norm_num [sign]
  have h := pairProductSum_double Finset.univ (fun t => sign (y t))
  simp only [hsgn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  have hTR : 0 < (T : ℝ) := by exact_mod_cast hT
  rw [normalizedSignSum, div_pow, Real.sq_sqrt hTR.le]
  unfold walshChar
  field_simp
  linarith

theorem normalizedSignSum_pairWalshCoeff_sum (hT : 0 < T) (k : ℕ) :
    ∑ I ∈ (Finset.univ : Finset (Fin T)).powersetCard 2,
        walshCoeff (fun y : Row T => (normalizedSignSum y)^k) I =
      (T : ℝ) / 2 * (fairSignMoment T (k+2) - fairSignMoment T k) := by
  unfold walshCoeff rawWalsh fairSignMoment uniformMean
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [← Finset.mul_sum, twoLetterWalsh_sum _ hT]
  simp_rw [show ∀ y : Row T, (normalizedSignSum y)^k * ((T : ℝ)/2 *
      ((normalizedSignSum y)^2-1)) =
      ((T : ℝ)/2)*((normalizedSignSum y)^(k+2)-(normalizedSignSum y)^k) by
    intro y
    rw [pow_add]
    ring]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, mul_div_assoc, sub_div]

end Paper
