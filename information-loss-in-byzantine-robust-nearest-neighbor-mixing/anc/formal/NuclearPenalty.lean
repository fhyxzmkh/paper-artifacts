import Water
import Tests
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n p : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E]

-- The rotated residual rows are orthogonal. Weight the rotated tests by their lengths.
def weightedRows (b : Coeff n) (s : Fin n → ℝ) (Y : Rows n E) : Rows n E :=
  WithLp.toLp 2 (fun i => s i • (turn b Y) i)

theorem penalty_dual (b : Coeff n) (h : orthoCoeff b) (h' : orthoCoeff (flipCoeff b))
    (Y R : Rows n E) (o : orthRows (turn b R)) :
    -reward (weightedRows b (fun i => ‖(turn b R) i‖) Y) ≤ ⟪Y,R⟫ := by
  let T := turn b R
  let Z := weightedRows b (fun i => ‖T i‖) Y
  have e : ⟪Z,rowPolar T⟫ = ⟪Y,R⟫ := by
    have e' : ⟪turn b Y,T⟫ = ⟪Y,R⟫ := (rowIso b h h').inner_map_map Y R
    rw [←e',PiLp.inner_apply,PiLp.inner_apply]
    apply sum_congr rfl
    intro i _
    change ⟪‖T i‖ • (turn b Y) i,‖T i‖⁻¹ • T i⟫ = _
    by_cases z : T i = 0
    · simp [z]
    rw [real_inner_smul_left,real_inner_smul_right,←mul_assoc,mul_inv_cancel₀
      (norm_ne_zero_iff.mpr z),one_mul]
  have u := reward_cap Z _ (act_neg _ (polar_valid T o))
  rw [inner_neg_right,e] at u
  exact neg_le.mp u

def stack (X : Fin n → E) : Rows n E := WithLp.toLp 2 X

theorem projected_penalty (J P R : Fin n → E) (S : Submodule ℝ E)
    (orth : ∀ i, R i ∈ Sᗮ)
    (b : Coeff n) (h : orthoCoeff b) (h' : orthoCoeff (flipCoeff b))
    (o : orthRows (turn b (stack R))) :
    let Y := stack (fun i => J i - S.starProjection (J i))
    let s := fun i => ‖(turn b (stack R)) i‖
    joint J P - reward (weightedRows b s Y) ≤ joint J (fun i => P i+R i) := by
  intro Y s
  have e : ⟪Y,stack R⟫ = joint J R := by
    rw [PiLp.inner_apply]
    refine sum_congr rfl fun i _ => ?_
    change ⟪J i-S.starProjection (J i),R i⟫ = _
    rw [inner_sub_left,orth i _ (S.starProjection_apply_mem _),sub_zero]
  have v := penalty_dual b h h' Y (stack R) o
  rw [e] at v
  simp only [joint,inner_add_right,sum_add_distrib]
  exact add_le_add_right v _
end NNM
