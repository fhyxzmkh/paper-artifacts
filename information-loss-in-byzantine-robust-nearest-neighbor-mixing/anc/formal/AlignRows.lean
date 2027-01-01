import RowValue
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

-- Rotate an aligned certificate back from orthogonal rows.
theorem frame_aligned (X : Rows n E) (F : Rows n E → ℝ)
    (U : Rows n E ≃ₗᵢ[ℝ] Rows n E) (pres : ∀ Y, reward (U Y) = reward Y)
    (orth : orthRows (U X)) (τ : ℝ) (p : 0 < τ)
    (budget : ∑ i, (max ‖(U X) i‖ τ)^2 = 1)
    (val : F X = ∑ i, max ‖(U X) i‖ τ) : Aligned n reward F X := by
  let Y := U X
  let b (i : Fin n) := excess ‖Y i‖ τ
  let B : Rows n E := WithLp.toLp 2 (fun i => (-b i * ‖Y i‖⁻¹) • Y i)
  have nn (i : Fin n) : 0 ≤ b i := le_max_right _ _
  have bn (i : Fin n) : ‖B i‖ = b i := by
    change ‖(-b i * ‖Y i‖⁻¹) • Y i‖ = _
    by_cases h : Y i = 0
    · simp [b,excess,h]
    · rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (nn i),
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h)),mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h),mul_one]
  have bo : orthRows B := by
    intro i j ne
    change ⟪(-b i * ‖Y i‖⁻¹) • Y i,(-b j * ‖Y j‖⁻¹) • Y j⟫ = 0
    rw [real_inner_smul_left,real_inner_smul_right,show ⟪Y i,Y j⟫ = 0 from orth i j ne,
        mul_zero,mul_zero]
  refine ⟨fun i => ‖Y i‖,τ,U.symm B,p,budget,?_,?_,?_,val⟩
  · rw [←pres,U.apply_symm_apply,orth_reward _ bo]
    exact sum_congr rfl (fun i _ => bn i)
  · rw [U.symm.norm_map,row_norm]
    exact sum_congr rfl (fun i _ => congrArg (fun r : ℝ => r^2) (bn i))
  · rw [←U.inner_map_map (U.symm B) X,U.apply_symm_apply,PiLp.inner_apply,←sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    change ⟪(-b i * ‖Y i‖⁻¹) • Y i,Y i⟫ = -(b i * ‖Y i‖)
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq]
    by_cases h : Y i = 0
    · simp [h]
    · rw [mul_assoc,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h),neg_mul]

-- Existence of a positive fill level on the open unit ball.
omit [FiniteDimensional ℝ E] in
theorem fill_level (X : Rows n E) (hn : 0 < n) (h : ‖X‖ < 1) :
    ∃ τ : ℝ, 0 < τ ∧ ∑ i, (max ‖X i‖ τ)^2 = 1 := by
  let f (t : ℝ) := ∑ i, (max ‖X i‖ t)^2
  have cont : Continuous f := by
    unfold f
    exact continuous_finsetSum _ (fun i _ => (continuous_const.max continuous_id).pow _)
  have lo : f 0 < 1 := by
    have e : f 0 = ‖X‖^2 := by simp only [f,max_eq_left (norm_nonneg _),row_norm]
    rw [e]
    nlinarith [norm_nonneg X]
  have hi : 1 ≤ f 1 := by
    calc
      _ ≤ ∑ _i : Fin n, (1:ℝ)^2 := by simpa using (show (1:ℝ) ≤ n by exact_mod_cast hn)
      _ ≤ _ := sum_le_sum (fun i _ => pow_le_pow_left₀ zero_le_one (le_max_right _ _) 2)
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc zero_le_one cont.continuousOn
    (show (1:ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨lo.le,hi⟩)
  exact ⟨t,lt_of_le_of_ne ht.1 (by intro z; rw [←z] at e; exact lo.ne e),e⟩
end NNM
