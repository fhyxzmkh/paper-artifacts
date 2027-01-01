import QuaternionRows
open Matrix Finset
noncomputable section
namespace NNM

variable {I J : Type} {k : ℕ}

def blockPair (D : Sq I) (T : Sq J) : Sq (I ⊕ J) := fromBlocks D 0 0 T

lemma joint_gram [Fintype I] [Fintype J] (D : Sq I) (T : Sq J) :
    (blockPair D T)ᵀ * blockPair D T = blockPair (Dᵀ * D) (Tᵀ * T) := by
  simp [blockPair,fromBlocks_transpose,fromBlocks_multiply]

lemma joint_sub (D F : Sq I) (T V : Sq J) :
    blockPair D T - blockPair F V = blockPair (D-F) (T-V) := by
  ext (i|i) (j|j) <;> simp [blockPair]

def report (k : ℕ) (D : Sq I) (c s x y z : ℝ) :=
  blockPair D (tiles k (c*s*x) (c*y) (c*z))

lemma report_gram [Fintype I] (k : ℕ) (D : Sq I) (c s x y z : ℝ) (hs : s^2 = 1) :
    (report k D c s x y z)ᵀ * report k D c s x y z =
      blockPair (Dᵀ * D) ((c^2*(x^2+y^2+z^2)) • (1 : Sq (Tail k))) := by
  unfold report
  rw [joint_gram,tiles_gram]
  have eq : (c*s*x)^2+(c*y)^2+(c*z)^2=c^2*(x^2+y^2+z^2) := by
    simp only [mul_pow,hs]; ring
  rw [eq]

lemma report_diff (k : ℕ) (D F : Sq I) (c s x y z a b d : ℝ) :
    report k D c s x y z - report k F c s a b d =
      report k (D-F) c s (x-a) (y-b) (z-d) := by
  unfold report
  rw [joint_sub,tiles_lin,tiles_lin k (c*s*a),tiles_lin k (c*s*(x-a))]
  congr 1
  module

variable {ι : Type} [Fintype ι]

lemma joint_sum (p : ι → ℝ) (D : ι → Sq I) (T : ι → Sq J) :
    ∑ i, p i • blockPair (D i) (T i) =
      blockPair (∑ i, p i • D i) (∑ i, p i • T i) := by
  ext (i|i) (j|j) <;> simp [blockPair,Matrix.sum_apply]

def dotW (p x : ι → ℝ) := ∑ i, p i * x i

theorem report_sum (k : ℕ) (p : ι → ℝ) (D : ι → Sq I) (c s : ℝ) (x y z : ι → ℝ) :
    ∑ i, p i • report k (D i) c s (x i) (y i) (z i) =
      report k (∑ i, p i • D i) c s (dotW p x) (dotW p y) (dotW p z) := by
  unfold report
  rw [joint_sum]
  congr 1
  have f (a b : ℝ) (v : ι → ℝ) (M : Sq (Tail k)) :
      ∑ i, p i • ((a*b*v i) • M) = (a*b*dotW p v) • M := by
    simp only [smul_smul,←sum_smul,dotW,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  have g (a : ℝ) (v : ι → ℝ) (M : Sq (Tail k)) :
      ∑ i, p i • ((a*v i) • M) = (a*dotW p v) • M := by simpa using f a 1 v M
  conv_lhs => arg 2; ext i; rw [tiles_lin]
  simp only [smul_add,sum_add_distrib,f,g]
  exact (tiles_lin _ _ _ _).symm
end NNM
