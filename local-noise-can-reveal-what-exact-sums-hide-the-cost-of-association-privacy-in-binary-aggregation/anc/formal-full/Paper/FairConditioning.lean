import Paper.Feedback

set_option autoImplicit false

namespace Paper

variable {m : ℕ}

private abbrev Bits (m : ℕ) := Fin m → Bool

private theorem binaryCount_perm (e : Equiv.Perm (Fin m)) (w : Bits m) :
    binaryCount (w ∘ e) = binaryCount w := by
  apply Fin.ext
  let q := e.subtypeEquiv (p := fun i => (w ∘ e) i = true)
    (q := fun i => w i = true) (fun _ => Iff.rfl)
  simpa only [Fintype.card_subtype, binaryCount] using Fintype.card_congr q

private def permuteBits (e : Equiv.Perm (Fin m)) : Bits m ≃ Bits m where
  toFun w := w ∘ e
  invFun w := w ∘ e.symm
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

noncomputable def fiberCount (k : Fin (m + 1)) : ℝ :=
  ∑ w : Bits m, if binaryCount w = k then 1 else 0

noncomputable def selectedBitSum (k : Fin (m + 1)) (i : Fin m) : ℝ :=
  ∑ w : Bits m, if binaryCount w = k then sign (w i) else 0

theorem selectedBitSum_eq (k : Fin (m + 1)) (i j : Fin m) :
    selectedBitSum k i = selectedBitSum k j := by
  classical
  let e := Equiv.swap i j
  refine Fintype.sum_equiv (permuteBits e) _ _ ?_
  intro w
  change (if binaryCount w = k then sign (w i) else 0) =
    if binaryCount (w ∘ e) = k then sign (w (e j)) else 0
  rw [binaryCount_perm, Equiv.swap_apply_right]

private theorem sum_sign_eq_count (w : Bits m) :
    ∑ i, sign (w i) = 2 * ((binaryCount w).val : ℝ) - m := by
  let x : Matrix m 1 := fun i _ => w i
  have he := congrArg (fun z : ℤ => (z : ℝ)) (signSums_eq_countPos x 0)
  simp only [signSums, x] at he
  push_cast at he
  change (∑ i, ((if w i = true then (1 : ℤ) else -1) : ℝ)) =
    2 * ((binaryCount w).val : ℝ) - m at he
  have hterm (i : Fin m) :
      ((if w i = true then (1 : ℤ) else -1) : ℝ) = sign (w i) := by
    cases w i <;> norm_num [sign]
  simp only [hterm] at he
  exact he

theorem fairBit_conditionalSignMean (k : Fin (m + 1)) (i : Fin m) :
    selectedBitSum k i = (2 * (k.val : ℝ) - m) / m * fiberCount k := by
  have hs : ∑ j, selectedBitSum k j = (m : ℝ) * selectedBitSum k i := by
    simp only [selectedBitSum_eq k _ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hchoose (w : Bits m) : (∑ j, if binaryCount w = k then sign (w j) else (0 : ℝ)) =
      (2 * (k.val : ℝ) - m) * (if binaryCount w = k then 1 else 0) := by
    by_cases hk : binaryCount w = k
    · simp [hk, sum_sign_eq_count]
    · simp [hk]
  have hall : ∑ j, selectedBitSum k j = (2 * (k.val : ℝ) - m) * fiberCount k := by
    unfold selectedBitSum fiberCount
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun w _ => hchoose w)
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt i.isLt)
  field_simp
  rw [← hall, hs]
  ring

section Product

variable {T : ℕ} {A : Fin T → Type*} [∀ t, Fintype (A t)]
variable {B : Fin T → Type*} [∀ t, DecidableEq (B t)]

/-- A fiber of coordinatewise observations factors over independent columns. -/
theorem conditional_fiber_tensor
    (p f : (t : Fin T) → A t → ℝ) (obs : (t : Fin T) → A t → B t) (k : (t : Fin T) → B t) :
    (∑ w : (t : Fin T) → A t, if (∀ t, obs t (w t) = k t) then
      (∏ t, p t (w t)) * (∏ t, f t (w t)) else 0) =
      ∏ t, ∑ a, if obs t a = k t then p t a * f t a else 0 := by
  classical
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : ∀ t, obs t (w t) = k t
  · have hright (t : Fin T) :
        (if obs t (w t) = k t then p t (w t) * f t (w t) else 0) =
          p t (w t) * f t (w t) := ite_eq_left (h t)
    rw [ite_eq_left h]
    simp only [hright, Finset.prod_mul_distrib]
  · rw [ite_eq_right h]
    obtain ⟨t, ht⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)).symm

theorem conditional_fiber_expectation_tensor
    (p f : (t : Fin T) → A t → ℝ) (obs : (t : Fin T) → A t → B t) (k : (t : Fin T) → B t) :
    (∑ w : (t : Fin T) → A t, if (∀ t, obs t (w t) = k t) then
      (∏ t, p t (w t)) * (∏ t, f t (w t)) else 0) /
      (∑ w : (t : Fin T) → A t, if (∀ t, obs t (w t) = k t) then ∏ t, p t (w t) else 0) =
      ∏ t, (∑ a, if obs t a = k t then p t a * f t a else 0) /
        (∑ a, if obs t a = k t then p t a else 0) := by
  rw [conditional_fiber_tensor, Finset.prod_div_distrib]
  have hh := conditional_fiber_tensor p (fun _ _ => 1) obs k
  simp only [Finset.prod_const_one, mul_one] at hh
  rw [hh]

end Product

end Paper