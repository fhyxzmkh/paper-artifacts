import NuclearPenalty
import Bridge
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n p : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E]

def rankRow (u : EuclideanSpace ℝ (Fin p)) (v : E) : Rows p E :=
  WithLp.toLp 2 fun i => u i • v

omit [FiniteDimensional ℝ E] in
lemma rankRow_inner (u : EuclideanSpace ℝ (Fin p)) (v : E)
    (x : EuclideanSpace ℝ (Fin p)) (y : E) :
    ⟪rankRow u v,rankRow x y⟫ = ⟪u,x⟫*⟪v,y⟫ := by
  simp only [PiLp.inner_apply,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  change ⟪u i • v,x i • y⟫ = _
  rw [real_inner_smul_left,real_inner_smul_right]
  simp [mul_comm,mul_left_comm]

theorem scale_action (A : Rows p E) (r : ℝ) (pos : 0 < r)
    (bound : ∀ i, lengths A i ≤ r) : r⁻¹ • A ∈ actions p E := by
  let b := leftBasis A
  have h := (diagonalize A).choose_spec
  have o : orthRows (turn b A) := h.2.2
  have g : r⁻¹ • turn b A ∈ actions p E := by
    apply orth_act
    · intro i j ne
      change ⟪r⁻¹ • (turn b A) i,r⁻¹ • (turn b A) j⟫ = _
      rw [real_inner_smul_left,real_inner_smul_right,o i j ne,mul_zero,mul_zero]
    · intro i
      change ‖r⁻¹ • (turn b A) i‖ ≤ 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),←div_eq_inv_mul]
      exact (div_le_one pos).mpr (bound i)
  have e := turn_act (flipCoeff b) h.2.1 _ g
  rw [map_smul,show turn (flipCoeff b) (turn b A) = A from turn_inv _ h.2.1 A] at e
  exact e

theorem rotate_transfer (R V : Fin n → E) (g : SameGram V R) :
    let b := leftBasis (stack V)
    orthRows (turn b (stack R)) ∧ ∀ i, ‖(turn b (stack R)) i‖ = lengths (stack V) i := by
  intro b
  have e (i j : Fin n) : ⟪(turn b (stack V)) i,(turn b (stack V)) j⟫ =
      ⟪(turn b (stack R)) i,(turn b (stack R)) j⟫ := same_inner V R g (b i) (b j)
  constructor
  · intro i j ne
    rw [←e]
    exact rotate_orth (stack V) i j ne
  · intro i
    have h := e i i
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    change _ = ‖(turn b (stack V)) i‖
    nlinarith [norm_nonneg ((turn b (stack R)) i),norm_nonneg ((turn b (stack V)) i)]
end NNM
