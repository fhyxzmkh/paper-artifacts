import PairGame
import Mathlib.Analysis.InnerProductSpace.PiL2
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
abbrev Rows (n : ℕ) (E : Type) [NormedAddCommGroup E] := PiLp 2 (fun _ : Fin n => E)
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- The transpose maps coefficient vectors into the feature space.
def actions (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Set (Rows n E) := {a | ∀ z : Fin n → ℝ, ‖∑ i, z i • a i‖^2 ≤ ∑ i, (z i)^2}

def orthRows (D : Rows n E) : Prop := ∀ i j, i ≠ j → ⟪D i,D j⟫ = 0

theorem row_norm (D : Rows n E) : ‖D‖^2 = ∑ i, ‖D i‖^2 := by
  rw [←real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp only [real_inner_self_eq_norm_sq]

lemma act_row {A : Rows n E} (a : A ∈ actions n E) (i : Fin n) : ‖A i‖ ≤ 1 := by
  have b := a (fun j => if j=i then 1 else 0)
  have e : ‖A i‖^2 ≤ 1 := by simpa [ite_pow,ite_smul] using b
  nlinarith [norm_nonneg (A i)]

theorem act_radius {A : Rows n E} (a : A ∈ actions n E) : ‖A‖^2 ≤ (n:ℝ) := by
  rw [row_norm]
  calc
    _ ≤ ∑ _i : Fin n, (1:ℝ)^2 := sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (act_row a i) 2
    _ = _ := by simp

theorem orth_act (A : Rows n E) (o : orthRows A) (b : ∀ i, ‖A i‖ ≤ 1) :
    A ∈ actions n E := by
  intro z
  rw [←real_inner_self_eq_norm_sq,sum_inner]
  apply sum_le_sum
  intro i hi
  rw [inner_sum,sum_eq_single_of_mem i hi]
  · rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
    have u := pow_le_pow_left₀ (norm_nonneg _) (b i) 2
    nlinarith only [mul_le_mul_of_nonneg_left u (sq_nonneg (z i))]
  · intro j _ ne
    rw [real_inner_smul_left,real_inner_smul_right,o i j (Ne.symm ne),mul_zero,mul_zero]

def rowPolar (D : Rows n E) : Rows n E := WithLp.toLp 2 (fun i => ‖D i‖⁻¹ • D i)

theorem polar_valid (D : Rows n E) (o : orthRows D) : rowPolar D ∈ actions n E := by
  apply orth_act
  · intro i j ne
    change ⟪‖D i‖⁻¹ • D i,‖D j‖⁻¹ • D j⟫ = 0
    rw [real_inner_smul_left,real_inner_smul_right,o i j ne,mul_zero,mul_zero]
  · intro i
    change ‖‖D i‖⁻¹ • D i‖ ≤ 1
    by_cases h : D i = 0
    · simp [h]
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem polar_value (D : Rows n E) : ⟪D,rowPolar D⟫ = ∑ i, ‖D i‖ := by
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  change ⟪D i,‖D i‖⁻¹ • D i⟫ = _
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,sq]
  by_cases h : D i = 0
  · simp [h]
  · rw [inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h)]

theorem row_cap (D : Rows n E) (A : Rows n E) (ha : A ∈ actions n E) :
    ⟪D,A⟫ ≤ ∑ i, ‖D i‖ := by
  rw [PiLp.inner_apply]
  exact sum_le_sum fun i _ => (real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (act_row ha i))
end NNM
