import Paper.ScalarRisk.Count

set_option autoImplicit false

namespace Paper.ScalarRisk

variable {n T : ℕ}

private noncomputable def rowMarginal (Q : Channel T) (x : Row T) (t : Fin T) (b : Bool) : ℝ :=
  ∑ y, if y t = b then Q.weight x y else 0

private theorem rowMarginal_nonneg (Q : Channel T) (x : Row T) (t : Fin T) (b : Bool) :
    0 ≤ rowMarginal Q x t b := by
  unfold rowMarginal
  apply Finset.sum_nonneg
  intro y _
  split
  · exact Q.nonneg x y
  · exact le_rfl

private theorem rowMarginal_add (Q : Channel T) (x : Row T) (t : Fin T) :
    rowMarginal Q x t true + rowMarginal Q x t false = 1 := by
  unfold rowMarginal
  rw [← Finset.sum_add_distrib, ← Q.mass x]
  apply Finset.sum_congr rfl
  intro y _
  cases y t <;> simp

private theorem rowMarginal_sub (Q : Channel T) (x : Row T) (t : Fin T) :
    rowMarginal Q x t true - rowMarginal Q x t false = ∑ y, Q.weight x y * sign (y t) := by
  unfold rowMarginal
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  cases y t <;> simp [sign]

theorem rowMarginal_eq_transition {Q : Channel T} {μ : Fin T → ℝ}
    (h : Calibrated Q μ) (x : Row T) (t : Fin T) (b : Bool) :
    rowMarginal Q x t b = transition (μ t) (x t) b := by
  have hm := rowMarginal_add Q x t
  have hs := (rowMarginal_sub Q x t).trans ((h t).2 x)
  cases hx : x t <;> cases b <;> simp [transition, sign, hx] at hs ⊢ <;> linarith

theorem calibrated_gain_mem_Icc {Q : Channel T} {μ : Fin T → ℝ}
    (h : Calibrated Q μ) (t : Fin T) : μ t ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(h t).1.le, ?_⟩
  let x : Row T := fun _ => true
  have hm := rowMarginal_add Q x t
  have hs := (rowMarginal_sub Q x t).trans ((h t).2 x)
  simp only [x, sign, ite_true, mul_one] at hs
  linarith [rowMarginal_nonneg Q x t false]

theorem outputWeight_column_mass {Q : Channel T} {μ : Fin T → ℝ}
    (h : Calibrated Q μ) (x : Matrix n T) (t : Fin T) (z : Bits n) :
    ∑ y : Matrix n T, (if (fun i => y i t) = z then outputWeight Q x y else 0) =
      bitWeight (μ t) (fun i => x i t) z := by
  classical
  calc
    _ = ∑ y : Matrix n T, ∏ i, if y i t = z i then Q.weight (x i) (y i) else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases he : (fun i => y i t) = z
      · simpa only [he, ite_true, outputWeight] using
          (Finset.prod_congr rfl (fun i _ =>
            (ite_eq_left (congrFun he i)).symm) :
            (∏ i, Q.weight (x i) (y i)) =
              ∏ i, if y i t = z i then Q.weight (x i) (y i) else 0)
      · rw [ite_eq_right he]
        obtain ⟨i, hi⟩ := Function.ne_iff.mp he
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
    _ = _ := by
      rw [← Fintype.prod_sum (fun (i : Fin n) (u : Row T) => if u t = z i then Q.weight (x i) u else 0)]
      unfold bitWeight
      apply Finset.prod_congr rfl
      intro i _
      exact rowMarginal_eq_transition h (x i) t (z i)

theorem expect_column_eq_scalar {Q : Channel T} {μ : Fin T → ℝ}
    (h : Calibrated Q μ) (x : Matrix n T) (t : Fin T) (f : Fin (n + 1) → ℝ) :
    expect Q x (fun k => f (k t)) = ∑ k, scalarMass n (μ t) (counts x t) k * f k := by
  classical
  rw [expect_eq_sum_outputWeight]
  unfold scalarMass
  rw [countMass_of_count_eq (μ t) (bitCount_representative (counts x t) :
    bitCount (representative (counts x t)) = bitCount (fun i => x i t)), sum_countMass_mul]
  calc
    ∑ y, outputWeight Q x y * f (counts y t) =
        ∑ y : Matrix n T, ∑ z : Bits n,
          (if (fun i => y i t) = z then outputWeight Q x y else 0) * f (bitCount z) := by
      apply Finset.sum_congr rfl
      intro y _
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rfl
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, outputWeight_column_mass h]

theorem column_loss_eq_scalar {Q : Channel T} {μ : Fin T → ℝ}
    (h : Calibrated Q μ) (x : Matrix n T) (t : Fin T) (d : Fin (n + 1) → ℝ) :
    loss Q x t (fun k => d (k t)) =
      squaredError (scalarMass n (μ t)) (scalarTarget n) d (counts x t) :=
  expect_column_eq_scalar h x t (fun k => (d k - fractionPos x t)^2)

theorem worst_column_loss_eq_scalar {Q : Channel T} {μ : Fin T → ℝ}
    (h : Calibrated Q μ) (t : Fin T) (d : Fin (n + 1) → ℝ) :
    (⨆ x : Matrix n T, loss Q x t (fun k => d (k t))) =
      worstError (scalarMass n (μ t)) (scalarTarget n) d := by
  apply le_antisymm
  · apply ciSup_le
    intro x
    rw [column_loss_eq_scalar h]
    exact squaredError_le_worstError _ _ _ _
  · apply worstError_le
    intro r
    let x : Matrix n T := fun i _ => representative r i
    have hx : counts x t = r := bitCount_representative r
    calc
      squaredError (scalarMass n (μ t)) (scalarTarget n) d r =
          squaredError (scalarMass n (μ t)) (scalarTarget n) d (counts x t) := congrArg _ hx.symm
      _ = loss Q x t (fun k => d (k t)) := (column_loss_eq_scalar h x t d).symm
      _ ≤ _ := le_ciSup (f := fun y : Matrix n T => loss Q y t (fun k => d (k t)))
        (Set.finite_range _).bddAbove x

end Paper.ScalarRisk
