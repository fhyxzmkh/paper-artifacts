import Graph
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
open Matrix Finset
noncomputable section
namespace NNM

abbrev Sq (I : Type) := Matrix I I ℝ
abbrev Tail (k : ℕ) := Fin 4 × Fin k

def quat (x y z : ℝ) : Sq (Fin 4) :=
  !![x,-y,-z,0; y,x,0,z; z,0,x,-y; 0,-z,y,x]

lemma quat_gram (x y z : ℝ) :
    (quat x y z)ᵀ * quat x y z = (x^2+y^2+z^2) • (1 : Sq (Fin 4)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quat, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

def tiles (k : ℕ) (x y z : ℝ) : Sq (Tail k) :=
  blockDiagonal fun _ => quat x y z

lemma tiles_gram (k : ℕ) (x y z : ℝ) :
    (tiles k x y z)ᵀ * tiles k x y z = (x^2+y^2+z^2) • (1 : Sq (Tail k)) := by
  unfold tiles
  rw [blockDiagonal_transpose,←blockDiagonal_mul,←blockDiagonal_one,←blockDiagonal_smul]
  exact congrArg blockDiagonal (funext fun _ => quat_gram x y z)

lemma tiles_lin (k : ℕ) (x y z : ℝ) :
    tiles k x y z = x • (1 : Sq (Tail k)) + y • tiles k 0 1 0 + z • tiles k 0 0 1 := by
  have e : quat x y z = x • (1 : Sq (Fin 4)) + y • quat 0 1 0 + z • quat 0 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quat]
  unfold tiles
  rw [←blockDiagonal_one,←blockDiagonal_smul,←blockDiagonal_smul,←blockDiagonal_smul,
    ←blockDiagonal_add,←blockDiagonal_add]
  exact congrArg blockDiagonal (funext fun _ => e)
end NNM
