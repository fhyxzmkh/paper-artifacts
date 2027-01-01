import GraphCollision
open Matrix Finset
noncomputable section
namespace NNM

variable {I : Type} [Fintype I] [DecidableEq I]

def house (v : I → ℝ) : Sq I := 1 - (2:ℝ) • vecMulVec v v

theorem house_gram (v : I → ℝ) (h : v ⬝ᵥ v = 1) :
    (house v)ᵀ * house v = 1 := by
  simp only [house,transpose_sub,transpose_one,transpose_smul,transpose_vecMulVec,
    sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,
    vecMulVec_mul_vecMulVec,h,one_smul]
  module

theorem house_dist (u v : I → ℝ) (h : u ⬝ᵥ u = 1) (g : v ⬝ᵥ v = 1) :
    energy (house u-house v) = 8*(1-(u ⬝ᵥ v)^2) := by
  have t (a b : I → ℝ) :
      trace (vecMulVec a a * vecMulVec b b) = (a ⬝ᵥ b)^2 := by
    rw [vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_smul,smul_eq_mul,sq]
  rw [show house u-house v = (2:ℝ) • vecMulVec v v - (2:ℝ) • vecMulVec u u by
    unfold house; abel]
  simp only [energy,transpose_sub,transpose_smul,transpose_vecMulVec,sub_mul,mul_sub,
    smul_mul_assoc,mul_smul_comm,trace_sub,trace_smul,t,h,g,smul_eq_mul]
  rw [dotProduct_comm v u]
  ring
end NNM
