import Gram
import GraphReport
import Mathlib.Analysis.InnerProductSpace.PiL2
open Finset Submodule
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {ι : Type} [Fintype ι]

def coeffVec (w : ι → ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 w
def missing (W : ι → ι → ℝ) (w : ι → ℝ) : Prop :=
  coeffVec w ∉ span ℝ (Set.range fun i => coeffVec (W i))

theorem small_kernel (W : ι → ι → ℝ) (w : ι → ℝ) (out : missing W w) :
    ∃ z : ι → ℝ, (∀ i, dotW (W i) z = 0) ∧ 0 < dotW w z ∧ ∀ i, z i^2 ≤ 1/4 := by
  obtain ⟨v,h,p⟩ := row_witness (fun i => coeffVec (W i)) (coeffVec w) out
  let C := 2*Real.sqrt (1+∑ i, (v i)^2)
  have pc : 0 < C := by unfold C; positivity
  let z i := v i / C
  have eq (a : ι → ℝ) : dotW a z = ⟪coeffVec a,v⟫ / C := by
    simp only [dotW,z,PiLp.inner_apply,←mul_div_assoc,←sum_div]
    congr 1
    apply sum_congr rfl
    intro i _
    simp [coeffVec,mul_comm]
  refine ⟨z,fun i => by rw [eq,h,zero_div],by rw [eq]; exact div_pos p pc,?_⟩
  intro i
  unfold z
  rw [div_pow,div_le_iff₀ (pow_pos pc 2)]
  have b := single_le_sum (f := fun j => (v j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
  unfold C
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith
end NNM
