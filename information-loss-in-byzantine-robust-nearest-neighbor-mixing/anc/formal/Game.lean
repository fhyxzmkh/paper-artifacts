import Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Sion
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- The action set represents N by support-function duality, e.g.
-- the spectral ball represents the nuclear norm. X is the normalized target set.
theorem game_value (X A : Set E) (N : E → ℝ)
    (hx : X.Nonempty) (kx : IsCompact (convexHull ℝ X))
    (ha : A.Nonempty) (ca : Convex ℝ A) (ka : IsCompact A)
    (cap : ∀ x, ∀ a ∈ A, ⟪x,a⟫ ≤ N x)
    (attain : ∀ x, ∃ a ∈ A, ⟪x,a⟫ = N x) :
    ∃ d ∈ convexHull ℝ X, ∃ a ∈ A,
      (∀ v ∈ convexHull ℝ X, N d ≤ N v) ∧
      (∀ x ∈ X, N d ≤ ⟪x,a⟫) ∧
      (∀ b ∈ A, ∃ x ∈ X, ⟪x,b⟫ ≤ N d) := by
  let C := convexHull ℝ X
  have cx : Convex ℝ C := convex_convexHull _ _
  have sub : X ⊆ C := subset_convexHull _ _
  have cv (y : E) : ConvexOn ℝ C (fun x => ⟪x,y⟫) := by
    refine ⟨cx,?_⟩
    intro u _ v _ α β _ _ _
    simp [inner_add_left,real_inner_smul_left]
  have cc (x : E) : ConcaveOn ℝ A (fun y => ⟪x,y⟫) := by
    refine ⟨ca,?_⟩
    intro u _ v _ α β _ _ _
    simp [inner_add_right,real_inner_smul_right]
  obtain ⟨d,hd,a,ha',saddle⟩ := Sion.exists_isSaddlePointOn
    (f:=fun x y : E => ⟪x,y⟫) (hx.mono sub) cx kx
    (fun y _ => (continuous_id.inner continuous_const).continuousOn.lowerSemicontinuousOn)
    (fun y _ => (cv y).quasiconvexOn) ca ha ka
    (fun x _ => (continuous_const.inner continuous_id).continuousOn.upperSemicontinuousOn)
    (fun x _ => (cc x).quasiconcaveOn)
  obtain ⟨b,hb,eq⟩ := attain d
  have bound (v : E) (hv : v ∈ C) : N d ≤ ⟪v,a⟫ := by
    rw [←eq]
    exact saddle v hv b hb
  refine ⟨d,hd,a,ha',fun v hv => (bound v hv).trans (cap v a ha'),fun x h => bound x (sub h),?_⟩
  intro y hy
  by_contra! h
  have cv' : Convex ℝ {x : E | N d < ⟪x,y⟫} := by
    intro u hu v hv α β hα hβ e
    change N d < ⟪u,y⟫ at hu
    change N d < ⟪v,y⟫ at hv
    change N d < ⟪α • u + β • v,y⟫
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    rcases lt_or_eq_of_le hα with hα'|hα'
    · nlinarith only [mul_lt_mul_of_pos_left hu hα',mul_le_mul_of_nonneg_left hv.le hβ,
        congrArg (fun z : ℝ => z * N d) e]
    · rw [←hα',show β=1 by linarith,zero_mul,one_mul,zero_add]
      exact hv
  have incl : X ⊆ {x : E | N d < ⟪x,y⟫} := fun _ hx' => h _ hx'
  exact (cap d y hy).not_gt (convexHull_min incl cv' hd)
end NNM
