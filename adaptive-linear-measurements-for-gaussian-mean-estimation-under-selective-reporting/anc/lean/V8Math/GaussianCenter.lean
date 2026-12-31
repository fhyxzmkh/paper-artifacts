import V8Math.SchurHermite

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {U : I → J → ℝ} {d : I → ℝ}

def centerAtG (f : ℝ → ℝ) (x : ℝ) := f x - ∫ y, f y ∂standardG

theorem centerAtG_lp {f : ℝ → ℝ} (hf : MemLp f 2 standardG) :
    MemLp (centerAtG f) 2 standardG := hf.sub (memLp_const _)

theorem centerAtG_mean {f : ℝ → ℝ} (hf : MemLp f 2 standardG) :
    (∫ x, centerAtG f x ∂standardG) = 0 := by
  unfold centerAtG
  rw [integral_sub (hf.integrable (by norm_num)) (integrable_const _),
    integral_const,probReal_univ,one_smul,sub_self]

theorem centerAtG_variance {f : ℝ → ℝ} (hf : MemLp f 2 standardG) :
    (∫ x, centerAtG f x^2 ∂standardG) =
      (∫ x, f x^2 ∂standardG)-(∫ x, f x ∂standardG)^2 := by
  let m := ∫ y, f y ∂standardG
  have he (x) : centerAtG f x^2 = f x^2-(2*m)*f x+m^2 := by
    change (f x-m)^2 = _
    ring
  have hi := (hf.integrable (by norm_num)).const_mul (2*m)
  simp_rw [he]
  rw [integral_add (f := fun x => f x^2-2*m*f x) (hf.integrable_sq.sub hi)
    (integrable_const _),integral_sub hf.integrable_sq hi,integral_const,probReal_univ,
    one_smul,integral_const_mul]
  unfold m
  ring

theorem centerAtG_second {f : ℝ → ℝ} (hf : MemLp f 2 standardG) :
    (∫ x, centerAtG f x^2 ∂standardG) ≤ ∫ x, f x^2 ∂standardG :=
  (centerAtG_variance hf).trans_le (sub_le_self _ (sq_nonneg _))

def axisTransform (U : I → J → ℝ) (g : I → ℝ → ℝ) (x : J → ℝ) (i : I) :=
  g i (rowRead (U i) x)

theorem GramBound.center_covariance (h : GramBound U d)
    (hu : ∀ i, rowRead (U i) (U i) = 1) {g : I → ℝ → ℝ}
    (hg : ∀ i, MemLp (g i) 2 standardG) {K : ℝ}
    (hk : ∀ i, d i * (∫ x, centerAtG (g i) x^2 ∂standardG) ≤ K) (w : I → ℝ) :
    (∫ x, rowRead w (axisTransform U (fun i => centerAtG (g i)) x)^2 ∂gaussianRows J) ≤
      K*vectorEnergy w := by
  refine (h.hermite hu (fun i => centerAtG_lp (hg i)) (fun i => centerAtG_mean (hg i)) w).trans ?_
  rw [vectorEnergy_eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hk i) (sq_nonneg _)

theorem axisTransform_lp (hu : ∀ i, rowRead (U i) (U i) = 1) {g : I → ℝ → ℝ}
    (hg : ∀ i, MemLp (g i) 2 standardG) (w : I → ℝ) :
    MemLp (fun x => rowRead w (axisTransform U g x)) 2 (gaussianRows J) := by
  apply memLp_finsetSum
  exact fun i _ => ((hg i).comp_measurePreserving (unit_axis_preserving (hu i))).const_mul _

end
end V8.RealModel
