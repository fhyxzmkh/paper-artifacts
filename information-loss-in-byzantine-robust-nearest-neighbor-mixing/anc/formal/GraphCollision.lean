import GraphReport
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open Matrix Finset
noncomputable section
namespace NNM

variable {I : Type} [Fintype I]
def energy (D : Sq I) : ℝ := (Dᵀ * D).trace

theorem report_energy (k : ℕ) (D : Sq I) (c s x y z : ℝ) (hs : s^2=1) :
    energy (report k D c s x y z) = energy D + 4*k*c^2*(x^2+y^2+z^2) := by
  unfold energy
  rw [report_gram _ _ _ _ _ _ _ hs]
  simp [trace,blockPair,Fintype.sum_sum_type,Matrix.diag_apply,Tail]
  ring

theorem report_unit [DecidableEq I] (k : ℕ) (D : Sq I) (c s x y z r : ℝ) (hs : s^2=1)
    (h : Dᵀ*D = r • (1 : Sq I)) (q : x^2+y^2+z^2=1) (hr : r ≠ 0) (hc : c ≠ 0) :
    IsUnit (report k D c s x y z) := by
  let M := report k D c s x y z
  let B := blockPair (r⁻¹ • (1 : Sq I)) ((c^2)⁻¹ • (1 : Sq (Tail k)))
  have l : (B*Mᵀ)*M = 1 := by
    rw [mul_assoc,show Mᵀ*M = _ from report_gram k D c s x y z hs,h,q,mul_one]
    simp [B,blockPair,fromBlocks_multiply,smul_smul,hr,hc,fromBlocks_one]
  exact (Matrix.isUnit_iff_isUnit_det M).mpr (Matrix.isUnit_det_of_left_inverse l)

variable {ι : Type} [Fintype ι]
def release (k : ℕ) (D : ι → Sq I) (c s : ℝ) (x y z : ι → ℝ) (p : ι → ℝ) :=
  ∑ i, p i • report k (D i) c s (x i) (y i) (z i)

theorem all_gram (k : ℕ) (D : ι → Sq I) (c : ℝ) (x y z p : ι → ℝ) :
    let A := release k D c 1 x y z p
    let B := release k D c (-1) x y z p
    Aᵀ * A = Bᵀ * B := by
  dsimp only [release]
  rw [report_sum,report_sum,report_gram _ _ _ 1 _ _ _ (by norm_num),
    report_gram _ _ _ (-1) _ _ _ (by norm_num)]

omit [Fintype I] in
theorem graph_mixed (k : ℕ) (D : ι → Sq I) (c : ℝ) (x y z : ι → ℝ)
    (W : ι → ι → ℝ) (kernel : ∀ i, dotW (W i) x = 0) (i : ι) :
    release k D c 1 x y z (W i) = release k D c (-1) x y z (W i) := by
  unfold release
  rw [report_sum,report_sum,kernel]
  simp [report]

omit [Fintype I] in
theorem graph_mean (k : ℕ) (D : ι → Sq I) (c s : ℝ) (x y z w : ι → ℝ)
    (hy : dotW w y = 0) (hz : dotW w z = 0) :
    release k D c s x y z w =
    blockPair (∑ i, w i • D i) ((c*s*dotW w x) • (1 : Sq (Tail k))) := by
  unfold release
  rw [report_sum,hy,hz]
  unfold report
  rw [tiles_lin]
  simp

omit [Fintype I] in
theorem graph_distinct (k : ℕ) (hk : 0 < k) (D : ι → Sq I) (c : ℝ)
    (hc : 0 < c) (x y z w : ι → ℝ) (a : 0 < dotW w x) :
    release k D c 1 x y z w ≠ release k D c (-1) x y z w := by
  unfold release
  rw [report_sum,report_sum]
  intro e
  let j : I ⊕ Tail k := Sum.inr (0,⟨0,hk⟩)
  have f := congrArg (fun M : Sq (I ⊕ Tail k) => M j j) e
  simp [j,report,blockPair,tiles,blockDiagonal_apply,quat] at f
  nlinarith
end NNM
