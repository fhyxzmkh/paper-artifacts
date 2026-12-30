import Paper.FairProjectionMoments
import Paper.RainbowProduct
import Paper.WalshLinearPower
import Paper.AverageMask

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {T j : ℕ}

def coloredRow (c : Fin T → Fin j) (r : Row T) (b : Row j) : Row T :=
  maskWith (b ∘ c) r

theorem coloredRow_involutive (c : Fin T → Fin j) (b : Row j) :
    Function.Involutive (fun r => coloredRow c r b) :=
  maskWith_involutive (b ∘ c)

private theorem uniformMean_swap (f : Row T → Row j → ℝ) :
    uniformMean (fun x => uniformMean (fun y => f x y)) =
      uniformMean (fun y => uniformMean (fun x => f x y)) := by
  simp only [uniformMean, ← Finset.sum_div]
  rw [Finset.sum_comm]
  ring

private theorem uniformMean_sum_finset {α : Type*} (s : Finset α) (f : α → Row j → ℝ) :
    uniformMean (fun b => ∑ y ∈ s, f y b) = ∑ y ∈ s, uniformMean (f y) := by
  unfold uniformMean
  rw [Finset.sum_comm, Finset.sum_div]

private theorem colorUniformMean_const_mul (a : ℝ) (f : Row j → ℝ) :
    uniformMean (fun b => a*f b) = a*uniformMean f := by
  unfold uniformMean
  rw [← Finset.mul_sum, mul_div_assoc]

theorem coloredProjection_eq_color_linear (c : Fin T → Fin j) (b : Row j) (x y : Row T) :
    rowProjection (fairDirection (coloredRow c x b)) y =
      ∑ d : Fin j, (∑ t ∈ colorClass c d, sign (maskWith x y t)/Real.sqrt T)*sign (b d) := by
  let a (t : Fin T) := sign (maskWith x y t)/Real.sqrt T
  have hh : rowProjection (fairDirection (coloredRow c x b)) y =
      ∑ t, a t*sign (b (c t)) := by
    unfold rowProjection fairDirection coloredRow a
    apply Finset.sum_congr rfl
    intro t _
    rw [sign_maskWith, sign_maskWith]
    simp only [Function.comp_apply]
    ring
  rw [hh]
  change _ = ∑ d : Fin j, (∑ t ∈ colorClass c d, a t)*sign (b d)
  simp only [Finset.sum_mul, colorClass, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single (c t)]
  · simp
  · intro d _ hd
    simp [Ne.symm hd]
  · simp

private theorem uniformMean_color_reindex (Q : Channel T) (c : Fin T → Fin j) (b : Row j) :
    uniformMean (fun r =>
      projectionMoment (Q.weight (coloredRow c r b)) (rowProjection (fairDirection r)) j *
        walshChar Finset.univ b) =
      uniformMean (fun x =>
        projectionMoment (Q.weight x) (rowProjection (fairDirection (coloredRow c x b))) j *
          walshChar Finset.univ b) := by
  rw [← uniformMean_maskWith (b ∘ c)]
  apply congrArg uniformMean
  funext x
  change projectionMoment (Q.weight (coloredRow c (coloredRow c x b) b))
      (rowProjection (fairDirection (coloredRow c x b))) j * walshChar Finset.univ b = _
  rw [show coloredRow c (coloredRow c x b) b = x from coloredRow_involutive c b x]

/-- After averaging the independent fair signs, the full color interaction is
the product of the sums within the color classes. -/
theorem uniformMean_coloredProjection_walsh (Q : Channel T) (c : Fin T → Fin j) :
    uniformMean (fun r => walshCoeff
      (fun b => projectionMoment (Q.weight (coloredRow c r b)) (rowProjection (fairDirection r)) j)
        Finset.univ) =
      (j.factorial : ℝ) * uniformMean (fun x => ∑ y, Q.weight x y *
        ∏ d : Fin j, ∑ t ∈ colorClass c d, sign (maskWith x y t)/Real.sqrt T) := by
  let A (x y : Row T) (d : Fin j) := ∑ t ∈ colorClass c d, sign (maskWith x y t)/Real.sqrt T
  let U (b : Row j) := walshChar Finset.univ b
  have hK (x y : Row T) :
      uniformMean (fun b => Q.weight x y * (rowProjection (fairDirection (coloredRow c x b)) y)^j *
        U b) = Q.weight x y * ((j.factorial : ℝ) * ∏ d, A x y d) := by
    simp only [mul_assoc, colorUniformMean_const_mul, coloredProjection_eq_color_linear]
    change _ * walshCoeff (fun b => (∑ d, A x y d*sign (b d))^j) Finset.univ = _
    rw [walshCoeff_linear_pow_full]
  calc
    _ = uniformMean (fun r => uniformMean (fun b =>
        projectionMoment (Q.weight (coloredRow c r b)) (rowProjection (fairDirection r)) j * U b)) := rfl
    _ = uniformMean (fun b => uniformMean (fun r =>
        projectionMoment (Q.weight (coloredRow c r b)) (rowProjection (fairDirection r)) j * U b)) :=
      uniformMean_swap _
    _ = uniformMean (fun b => uniformMean (fun x =>
        projectionMoment (Q.weight x) (rowProjection (fairDirection (coloredRow c x b))) j * U b)) :=
      congrArg uniformMean (funext (uniformMean_color_reindex Q c))
    _ = uniformMean (fun x => uniformMean (fun b =>
        projectionMoment (Q.weight x) (rowProjection (fairDirection (coloredRow c x b))) j * U b)) :=
      uniformMean_swap _
    _ = uniformMean (fun x => ∑ y, Q.weight x y * ((j.factorial : ℝ)*∏ d, A x y d)) := by
      simp only [projectionMoment, Finset.sum_mul, uniformMean_sum_finset, hK]
    _ = _ := by
      simp_rw [mul_left_comm (Q.weight _ _), ← Finset.mul_sum, colorUniformMean_const_mul]
      rfl

end Paper

