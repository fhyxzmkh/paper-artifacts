import Paper.FairConditioning
import Paper.Cube

set_option autoImplicit false

namespace Paper

theorem fiberCount_pos {m : ℕ} (k : Fin (m + 1)) : 0 < fiberCount k := by
  classical
  obtain ⟨y, hy⟩ := counts_surjective m 1 (fun _ => k)
  let w : Fin m → Bool := fun i => y i 0
  have hw : binaryCount w = k := congrFun hy 0
  have ht : (if binaryCount w = k then (1 : ℝ) else 0) ≤ fiberCount k :=
    Finset.single_le_sum (s := Finset.univ)
      (f := fun z : Fin m → Bool => if binaryCount z = k then 1 else 0)
      (fun z _ => by split <;> norm_num) (Finset.mem_univ w)
  rw [ite_eq_left hw] at ht
  linarith

theorem fairBit_conditionalSignMean_div {m : ℕ} (k : Fin (m + 1)) (i : Fin m) :
    selectedBitSum k i / fiberCount k = (2 * (k.val : ℝ) - m) / m := by
  rw [fairBit_conditionalSignMean k i, mul_div_cancel_right₀ _ (fiberCount_pos k).ne']

/-- With independent fair assignments in each column, conditioning on their counts
multiplies the conditional means for a set of marked coordinates. -/
theorem conditionalWalsh_fairColumns {T : ℕ} (m : Fin T → ℕ)
    (i : (t : Fin T) → Fin (m t)) (k : (t : Fin T) → Fin (m t + 1))
    (s : Fin T → ℝ) (I : Finset (Fin T)) :
    (∑ w : (t : Fin T) → Fin (m t) → Bool,
      if (∀ t, binaryCount (w t) = k t) then ∏ t ∈ I, s t * sign (w t (i t)) else 0) /
      (∑ w : (t : Fin T) → Fin (m t) → Bool, if (∀ t, binaryCount (w t) = k t) then 1 else 0) =
      ∏ t ∈ I, s t * ((2 * ((k t).val : ℝ) - m t) / m t) := by
  classical
  let g (t : Fin T) (w : Fin (m t) → Bool) := if t ∈ I then s t * sign (w (i t)) else 1
  have h := conditional_fiber_expectation_tensor
    (A := fun t => Fin (m t) → Bool) (B := fun t => Fin (m t + 1))
    (fun _ _ => 1) g (fun _ => binaryCount) k
  simp only [Finset.prod_const_one, one_mul] at h
  have hprod (w : (t : Fin T) → Fin (m t) → Bool) : (∏ t, g t (w t)) =
      ∏ t ∈ I, s t * sign (w t (i t)) := by
    simp only [g, ← Finset.prod_filter]
    rw [show Finset.univ.filter (fun t => t ∈ I) = I from by ext t; simp]
  simp only [hprod] at h
  rw [h]
  have hI : I = Finset.univ.filter (fun t => t ∈ I) := by ext t; simp
  conv_rhs => rw [hI, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro t _
  change (∑ a, if binaryCount a = k t then g t a else 0) / fiberCount (k t) = _
  by_cases ht : t ∈ I
  · simp only [ht, ite_true, g]
    have he (w : Fin (m t) → Bool) :
        (if binaryCount w = k t then s t * sign (w (i t)) else 0) =
          s t * (if binaryCount w = k t then sign (w (i t)) else 0) := by simp [mul_ite]
    simp only [he, ← Finset.mul_sum, mul_div_assoc]
    change s t * (selectedBitSum (k t) (i t) / fiberCount (k t)) = _
    rw [fairBit_conditionalSignMean_div]
  · simp only [ht, ite_false, g]
    change fiberCount (k t) / fiberCount (k t) = 1
    exact div_self (fiberCount_pos (k t)).ne'

end Paper