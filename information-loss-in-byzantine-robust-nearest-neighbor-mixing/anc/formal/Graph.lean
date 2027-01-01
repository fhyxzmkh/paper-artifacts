import Basic
open Finset
noncomputable section
namespace NNM

-- A target is determined on every fiber iff it vanishes on the kernel.
theorem fiber {U V T : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V]
    [Module ℝ V] [AddCommGroup T] [Module ℝ T] (A : U →ₗ[ℝ] V) (w : U →ₗ[ℝ] T) :
    (∀ x y, A x = A y → w x = w y) ↔ (∀ z, A z = 0 → w z = 0) := by
  constructor
  · intro h z hz
    simpa using h z 0 (by simpa using hz)
  · intro h x y e
    have d := h (x-y) (by rw [map_sub,e,sub_self])
    rwa [map_sub,sub_eq_zero] at d

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
def combine (w : ι → ℝ) (X : ι → E) := ∑ i, w i • X i

theorem row_recover (w a : ι → ℝ) (W : ι → ι → ℝ) (X : ι → E)
    (span : ∀ j, w j = ∑ i, a i * W i j) :
    combine a (fun i => combine (W i) X) = combine w X := by
  simp only [combine,Finset.smul_sum,smul_smul,span,Finset.sum_smul]
  rw [sum_comm]

theorem equivariant (R : E →ₗ[ℝ] E) (X : ι → E) (w : ι → ℝ) :
    combine w (fun i => R (X i)) = R (combine w X) := by
  simp [combine,map_sum]

-- P is the right projection on the span of all released matrix rows.
theorem reflected (P : E →ₗ[ℝ] E) (X : ι → E) (W : ι → ι → ℝ) (w : ι → ℝ)
    (fixed : ∀ i, P (combine (W i) X) = combine (W i) X) :
    let R : E →ₗ[ℝ] E := (2:ℝ) • P - LinearMap.id
    let Y := fun i => R (X i)
    (∀ i, combine (W i) Y = combine (W i) X) ∧
    combine w X + combine w Y = (2:ℝ) • P (combine w X) := by
  dsimp only
  constructor
  · intro i
    rw [equivariant]
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,fixed]
    module
  · rw [equivariant]
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply]
    module

theorem reward_bound (M N C : E) (A : E →ₗ[ℝ] ℝ)
    (pair : M+N=(2:ℝ) • C) (cap : A C ≤ ‖C‖) (p : 0 < ‖M‖)
    (same : ‖N‖ = ‖M‖) :
    1-‖C‖/‖M‖ ≤ max (1-A M/‖M‖) (1-A N/‖N‖) := by
  have a := congrArg A pair
  simp only [map_add,map_smul,smul_eq_mul] at a
  rw [same]
  rcases le_total (A M) (A N) with h | h
  · apply le_trans _ (le_max_left _ _)
    exact sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) p.le) _
  · apply le_trans _ (le_max_right _ _)
    exact sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) p.le) _

-- The common supported maximizer has identical reward throughout the orbit.
theorem common_reward (P : E →ₗ[ℝ] E) (M : E) (A : E →ₗ[ℝ] ℝ)
    (support : ∀ u, A u = A (P u)) (opt : A (P M) = ‖P M‖)
    (N : E) (fixed : P N = P M) (same : ‖N‖ = ‖M‖) :
    1-A N/‖N‖ = 1-‖P M‖/‖M‖ := by rw [support N,fixed,opt,same]

-- Row orthogonality of the four-dimensional block follows by signs and permutations.
theorem block_norm (x y z a b c d : ℝ) :
    (x*a-y*b-z*c)^2 + (y*a+x*b+z*d)^2 + (z*a+x*c-y*d)^2 + (-z*b+y*c+x*d)^2 =
    (x^2+y^2+z^2)*(a^2+b^2+c^2+d^2) := by ring
end NNM
