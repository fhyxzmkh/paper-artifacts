import RowModel
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem unused_frame [FiniteDimensional ℝ E] (S : Submodule ℝ E)
    (width : finrank ℝ S + n ≤ finrank ℝ E) :
    ∃ u : Fin n → E, (∀ i, u i ∈ Sᗮ) ∧ Orthonormal ℝ u := by
  have h : n ≤ finrank ℝ Sᗮ := by
    rw [← S.finrank_add_finrank_orthogonal] at width
    exact Nat.le_of_add_le_add_left width
  let b := stdOrthonormalBasis ℝ Sᗮ
  let f : Fin n → Fin (finrank ℝ Sᗮ) := Fin.castLE h
  refine ⟨fun i => (b (f i) : E),fun i => (b (f i)).property,?_⟩
  have inj : Function.Injective f := fun i j e => Fin.ext (congrArg (fun t : Fin (finrank ℝ Sᗮ) => t.val) e)
  have o := b.orthonormal.comp f inj
  rw [orthonormal_iff_ite] at o ⊢
  intro i j
  exact o i j

def appended (u : Fin n → E) (r : Fin n → ℝ) : Rows n E :=
  WithLp.toLp 2 (fun i => r i • u i)

lemma hidden_rows (S : Submodule ℝ E) (D Z : Rows n E)
    (d : ∀ i, D i ∈ S) (z : ∀ i, Z i ∈ Sᗮ) : ⟪D,Z⟫ = 0 := by
  rw [PiLp.inner_apply]
  exact sum_eq_zero fun i _ => z i _ (d i)

lemma cross_rows_zero (S : Submodule ℝ E) (D Z : Rows n E)
    (d : ∀ i, D i ∈ S) (z : ∀ i, Z i ∈ Sᗮ)
    (od : orthRows D) (oz : orthRows Z) :
    orthRows (D+Z) ∧ orthRows (D-Z) := by
  have l (i j : Fin n) : ⟪D i,Z j⟫ = 0 := z j _ (d i)
  have r (i j : Fin n) : ⟪Z i,D j⟫ = 0 := by rw [real_inner_comm,l]
  constructor
  · intro i j ne
    change ⟪D i+Z i,D j+Z j⟫ = 0
    simp only [inner_add_left,inner_add_right,l,r,od i j ne,oz i j ne,add_zero]
  · intro i j ne
    change ⟪D i-Z i,D j-Z j⟫ = 0
    simp only [inner_sub_left,inner_sub_right,l,r,od i j ne,oz i j ne,sub_zero]

theorem fill_rows [FiniteDimensional ℝ E] (S : Submodule ℝ E)
    (width : finrank ℝ S + n ≤ finrank ℝ E)
    (D : Rows n E) (d : ∀ i, D i ∈ S) (orth : orthRows D)
    (q : Fin n → ℝ) (ge : ∀ i, ‖D i‖ ≤ q i) (mass : ∑ i, q i^2 = 1) :
    ∃ Z : Rows n E, (∀ i, Z i ∈ Sᗮ) ∧ ⟪D,Z⟫ = 0 ∧
      ‖D‖^2 + ‖Z‖^2 = 1 ∧ orthRows (D+Z) ∧ orthRows (D-Z) ∧
      (∀ i, ‖(D+Z) i‖ = q i) ∧ ∀ i, ‖(D-Z) i‖ = q i := by
  obtain ⟨u,mem,o⟩ := unused_frame S width
  let r i := Real.sqrt (q i^2-‖D i‖^2)
  let Z := appended u r
  have z (i : Fin n) : Z i ∈ Sᗮ := Sᗮ.smul_mem (r i) (mem i)
  have oz : orthRows Z := by
    intro i j ne
    change ⟪r i • u i,r j • u j⟫ = 0
    rw [real_inner_smul_left,real_inner_smul_right,o.2 ne,mul_zero,mul_zero]
  have c (i : Fin n) : ‖D i‖^2 + ‖Z i‖^2 = q i^2 := by
    change ‖D i‖^2 + ‖r i • u i‖^2 = _
    have sq := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (ge i) 2)
    rw [norm_smul,o.1 i,mul_one,Real.norm_eq_abs,sq_abs,Real.sq_sqrt sq]
    ring
  obtain ⟨a,b⟩ := cross_rows_zero S D Z d z orth oz
  refine ⟨Z,z,hidden_rows S D Z d z,?_,a,b,?_,?_⟩
  · rw [row_norm,row_norm,←sum_add_distrib]
    exact (sum_congr rfl (fun i _ => c i)).trans mass
  · intro i
    change ‖D i + Z i‖ = q i
    have e := norm_add_sq_real (D i) (Z i)
    rw [z i _ (d i)] at e
    nlinarith [c i,(norm_nonneg _).trans (ge i),norm_nonneg (D i+Z i)]
  · intro i
    change ‖D i - Z i‖ = q i
    have e := norm_sub_sq_real (D i) (Z i)
    rw [z i _ (d i)] at e
    nlinarith [c i,(norm_nonneg _).trans (ge i),norm_nonneg (D i-Z i)]
end NNM
