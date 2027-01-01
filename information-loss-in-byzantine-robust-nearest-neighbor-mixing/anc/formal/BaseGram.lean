import GraphReport
import Mathlib.Analysis.Matrix.Order
open scoped MatrixOrder
open Matrix Finset
noncomputable section
namespace NNM

variable {I : Type} [Fintype I] [DecidableEq I]

def affinity (d : I → I → ℝ) : Sq I := Matrix.of fun i j => (1+d i j)⁻¹

theorem base_vectors (d : I → I → ℝ) (sym : ∀ i j, d i j = d j i)
    (diag : ∀ i, d i i = 0) (nn : ∀ i j, 0 ≤ d i j) :
    ∃ v : I → I → ℝ, (∀ i, v i ⬝ᵥ v i = 1) ∧ ∀ i j, i ≠ j →
      v i ⬝ᵥ v j = (1+d i j)⁻¹ / ((Fintype.card I : ℝ)+1) := by
  let n : ℝ := Fintype.card I
  let R := affinity d
  let G := n • (1 : Sq I) + R
  have hn : 0 ≤ n := by unfold n; positivity
  have hr (i j : I) : 0 ≤ R i j ∧ R i j ≤ 1 := by
    change 0 ≤ (1+d i j)⁻¹ ∧ (1+d i j)⁻¹ ≤ 1
    have u := nn i j
    exact ⟨by positivity,inv_le_one_of_one_le₀ (by linarith)⟩
  have ps : G.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · ext i j
      simp [G,R,affinity,Sq,Matrix.one_apply,eq_comm,sym j i]
    intro x
    have low (i j : I) : -(x i^2+x j^2) ≤ 2*x i*(R i j*x j) := by
      obtain ⟨a,b⟩ := hr i j
      nlinarith only [mul_nonneg a (sq_nonneg (x i+x j)),
        mul_nonneg (sub_nonneg.mpr b) (sq_nonneg (x i)),
        mul_nonneg (sub_nonneg.mpr b) (sq_nonneg (x j))]
    have l := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => low i j))
    simp only [sum_neg_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
      mul_assoc,←mul_sum] at l
    simp only [G,add_mulVec,smul_mulVec,one_mulVec,dotProduct,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,Pi.star_apply,star_trivial,mul_add,sum_add_distrib]
    have e : ∑ i, x i * (n*x i) = n * ∑ i, x i^2 := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [e]
    simp only [mulVec,dotProduct]
    unfold n
    linarith
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ps.nonneg
  have dot (i j : I) : (fun l => B l i) ⬝ᵥ (fun l => B l j) = G i j := by
    rw [hB]
    simp [Matrix.mul_apply,dotProduct]
  let r := Real.sqrt (n+1)
  have sq : r^2=n+1 := Real.sq_sqrt (by positivity)
  have rp : 0 < r := by unfold r; positivity
  refine ⟨fun i => r⁻¹ • fun l => B l i,?_,?_⟩
  · intro i
    rw [smul_dotProduct,dotProduct_smul,dot]
    simp [G,R,affinity,diag,←mul_assoc,←sq]
    field_simp
  · intro i j ne
    rw [smul_dotProduct,dotProduct_smul,dot]
    have e : G i j = (1+d i j)⁻¹ := by simp [G,R,affinity,Sq,ne]
    rw [e,smul_eq_mul,smul_eq_mul,←mul_assoc,←pow_two,inv_pow,sq]
    exact (div_eq_inv_mul _ _).symm
end NNM
