import PolicyReward
import GaussianRotation
import GaussianNuclear
open Matrix Real MeasureTheory ProbabilityTheory Finset InnerProductSpace
namespace Polar
noncomputable section
variable {n : ℕ}
local notation "J" => Fin (n+1)
local notation "Sq" => (J → J → ℝ)
abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (n+1) × Fin (n+1))

def vec (x : Sq) : Ambient n := WithLp.toLp 2 (fun ij => x ij.1 ij.2)
def white (n : ℕ) : (Fin (n+1) → Fin (n+1) → ℝ) →L[ℝ] Ambient n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => √(dim n) • vec x
    map_add' := by intro x y; ext i; simp [vec,mul_add]
    map_smul' := by intro a x; ext i; simp [vec,mul_left_comm] }

lemma vec_norm_sq (x : Sq) : ‖vec x‖^2 = ∑ i, ∑ j, (x i j)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]; rfl

lemma white_coeff (y : Ambient n) (i j : J) :
    basisCoeff ((innerSL ℝ y).comp (white n)) i j = √(dim n)*y (i,j) := by
  change ⟪y,√(dim n) • vec (Pi.single i (Pi.single j 1))⟫_ℝ = _
  rw [real_inner_smul_right,EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fintype.sum_prod_type]
  simp [vec, Pi.single_apply,ite_apply]

theorem white_law (n : ℕ) : MeasurePreserving (white n) (ensemble n) (stdGaussian (Ambient n)) := by
  refine ⟨(white n).measurable,?_⟩
  apply Measure.ext_of_charFun
  funext y
  have he : charFun ((ensemble n).map (white n)) y =
      charFunDual (ensemble n) ((innerSL ℝ y).comp (white n)) := by
    rw [charFun_apply,integral_map (white n).measurable.aemeasurable (by fun_prop),
      charFunDual_apply]
    simp only [ContinuousLinearMap.comp_apply,innerSL_apply_apply,real_inner_comm y]
  let A := basisCoeff ((innerSL ℝ y).comp (white n))
  have et : (Aᵀ*A).trace = dim n * ‖y‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
    simp only [A,Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,white_coeff,
      ← sq, mul_pow,sq_sqrt (dim_pos n).le,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he,matrix_char,et,charFun_stdGaussian]
  have hz : (dim n:ℂ) ≠ 0 := by exact_mod_cast (dim_pos n).ne'
  congr 1
  rw [Complex.ofReal_mul,Complex.ofReal_pow]
  field_simp

def gain (q : Policy (Ambient n)) (k : ℕ) (W : Answers k → Ambient n) (x : Sq) :=
  ⟪W ((play q k).hist (white n x)),vec x⟫_ℝ

lemma scaled_gain (q : Policy (Ambient n)) (k : ℕ) (W : Answers k → Ambient n) (x : Sq) :
    gain q k W x = ⟪W ((play q k).hist (white n x)),white n x⟫_ℝ / √(dim n) := by
  have hh : white n x = √(dim n) • vec x := rfl
  have hp := dim_pos n
  unfold gain
  rw [hh,real_inner_smul_right,mul_div_cancel_left₀ _ (by positivity)]

theorem matrix_reward (q : Policy (Ambient n)) (k : ℕ) {W : Answers k → Ambient n}
    (mw : Measurable W) (bw : ∀ h, ‖W h‖ ≤ √(dim n)) :
    Integrable (gain q k W) (ensemble n) ∧
    (∫ x, gain q k W x ∂ensemble n) ≤ √(k:ℝ) := by
  let f := fun y => ⟪W ((play q k).hist y),y⟫_ℝ
  have mf : Measurable f := by unfold f; have := (play q k).mhist; fun_prop
  have hi : Integrable f (stdGaussian (Ambient n)) := reward_int (play q k) mw bw
  have e : gain q k W = fun x => f (white n x) / √(dim n) := funext (scaled_gain q k W)
  rw [e]
  refine ⟨((white_law n).integrable_comp_of_integrable hi).div_const _,?_⟩
  rw [integral_div,← integral_map (white n).measurable.aemeasurable mf.aestronglyMeasurable,
      (white_law n).map_eq,div_le_iff₀ (sqrt_pos.mpr (dim_pos n)),mul_comm]
  exact reward_ceiling q k mw bw (sqrt_nonneg _)

end
end Polar

#print axioms Polar.vec_norm_sq
#print axioms Polar.white_coeff
#print axioms Polar.white_law
#print axioms Polar.scaled_gain
#print axioms Polar.matrix_reward
