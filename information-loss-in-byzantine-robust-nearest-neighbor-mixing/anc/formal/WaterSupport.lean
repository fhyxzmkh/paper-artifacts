import Water
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n : ℕ} {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

theorem support_fill (X B : Rows n E) (o : orthRows X) (q : Fin n → ℝ)
    (ge : ∀ i, ‖X i‖ ≤ q i) (mass : ∑ i, q i^2 = 1)
    (K : ℝ) (hk : 0 ≤ K) (bound : (n:ℝ)+2*reward B+‖B‖^2 ≤ K^2) :
    ∑ i, q i ≤ ⟪B,X⟫ + K := by
  let A : Rows n E := WithLp.toLp 2 fun i => (q i)⁻¹ • X i
  have small (i : Fin n) : ‖A i‖ ≤ 1 := by
    change ‖(q i)⁻¹ • X i‖ ≤ 1
    rcases ((norm_nonneg _).trans (ge i)).eq_or_lt with e|p
    · simp [←e]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),←div_eq_inv_mul]
    exact (div_le_one p).mpr (ge i)
  have ha : A ∈ actions n E := by
    refine orth_act A ?_ small
    intro i j ne
    change ⟪(q i)⁻¹ • X i,(q j)⁻¹ • X j⟫ = 0
    rw [real_inner_smul_left,real_inner_smul_right,o i j ne,mul_zero,mul_zero]
  let v i := 1 - ⟪B i,A i⟫
  have vb (i : Fin n) : v i ^ 2 ≤ 1 - 2*⟪B i,A i⟫ + ‖B i‖^2 := by
    have h := (abs_real_inner_le_norm (B i) (A i)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (small i))
    have b := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at b
    unfold v
    linarith
  have c := reward_cap B _ (act_neg _ ha)
  rw [inner_neg_right,PiLp.inner_apply] at c
  have g := sum_le_sum (s := univ) (fun i _ => vb i)
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,←mul_sum,←row_norm] at g
  have b := sum_mul_sq_le_sq_mul_sq univ q v
  rw [mass,one_mul] at b
  have a : ∑ i, q i * v i ≤ K := by nlinarith
  have eq (i : Fin n) : q i * v i = q i - ⟪B i,X i⟫ := by
    have f : q i • A i = X i := by
      by_cases e : q i = 0
      · have z := ge i
        rw [e] at z
        rw [e,zero_smul,norm_le_zero_iff.mp z]
      exact smul_inv_smul₀ e (X i)
    unfold v
    rw [mul_sub,mul_one,←real_inner_smul_right,f]
  simp only [eq,sum_sub_distrib] at a
  rw [PiLp.inner_apply]
  linarith

theorem water_support (hn : 0 < n) (X B : Rows n E) (h : ‖X‖ ≤ 1)
    (K : ℝ) (hk : 0 ≤ K) (bound : (n:ℝ)+2*reward B+‖B‖^2 ≤ K^2) :
    water hn X ≤ ⟪B,X⟫ + K := by
  rw [←(rotate X).inner_map_map]
  exact support_fill _ _ (rotate_orth X) (filled hn X) (fun _ => le_max_left _ _)
    (water_mass hn X h) K hk (by rw [rotate_value,(rotate X).norm_map]; exact bound)
end NNM
