import Paper.ColoredProjection

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {T j : ℕ}

noncomputable def coloredIdealMoment (c : Fin T → Fin j) (μ : Fin T → ℝ) : ℝ :=
  (j.factorial : ℝ) * ∏ d : Fin j, ∑ t ∈ colorClass c d, μ t/Real.sqrt T

noncomputable def scaledMixedMomentGap (Q : Channel T) (μ : Fin T → ℝ) (j : ℕ) : ℝ :=
  (j.factorial : ℝ)/(Real.sqrt T)^j *
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin T))).filter (fun I => I.card = j),
      ((averagedMask Q).moment I - ∏ t ∈ I, μ t)

theorem avgMask_expect_of_reported (Q : Channel T) (f : Row T → ℝ) :
    uniformMean (fun x => ∑ y, Q.weight x y * f (maskWith x y)) =
      ∑ u, (averagedMask Q).weight u * f u := by
  have h (x : Row T) : (∑ y, Q.weight x y * f (maskWith x y)) =
      ∑ u, Q.weight x (maskWith x u) * f u :=
    Fintype.sum_equiv (maskEquiv x) _ _ (fun y => by
      change _ = Q.weight x (maskWith x (maskWith x y)) * f (maskWith x y)
      rw [maskWith_involutive x y])
  simp only [h, uniformMean, ← Finset.sum_div, averagedMask, div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]

set_option maxHeartbeats 1000000 in
theorem uniformMean_coloredProjection_avgMask (Q : Channel T) (c : Fin T → Fin j) :
    uniformMean (fun r => walshCoeff
      (fun b => projectionMoment (Q.weight (coloredRow c r b)) (rowProjection (fairDirection r)) j)
        Finset.univ) =
      (j.factorial : ℝ) * ∑ u, (averagedMask Q).weight u *
        ∏ d : Fin j, ∑ t ∈ colorClass c d, sign (u t)/Real.sqrt T := by
  rw [uniformMean_coloredProjection_walsh]
  exact congrArg ((j.factorial : ℝ) * ·) (avgMask_expect_of_reported Q
    (fun u => ∏ d : Fin j, ∑ t ∈ colorClass c d, sign (u t)/Real.sqrt T))

private theorem uniformColorMean_linear_products (hj : 0 < j) (a : Fin T → ℝ) :
    uniformColorMean (fun c : Fin T → Fin j => ∏ d, ∑ t ∈ colorClass c d, a t/Real.sqrt T) =
      ((j.factorial : ℝ)/(j : ℝ)^j) *
        ((∑ I ∈ (Finset.univ : Finset (Finset (Fin T))).filter (fun I => I.card = j),
          ∏ t ∈ I, a t) / (Real.sqrt T)^j) := by
  classical
  simp only [colorClass_prod_sum_eq_rainbow, uniformColorMean_rainbow_sum hj]
  congr 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro I hi
  have hc := (Finset.mem_filter.mp hi).2
  rw [Finset.prod_div_distrib, Finset.prod_const, hc]

private theorem colorMean_const_mul (a : ℝ) (f : (Fin T → Fin j) → ℝ) :
    uniformColorMean (fun c => a*f c) = a*uniformColorMean f := by
  unfold uniformColorMean
  rw [← Finset.mul_sum, mul_div_assoc]

private theorem colorMean_finset_sum {α : Type*} (A : Finset α) (f : α → (Fin T → Fin j) → ℝ) :
    uniformColorMean (fun c => ∑ a ∈ A, f a c) = ∑ a ∈ A, uniformColorMean (f a) := by
  unfold uniformColorMean
  rw [Finset.sum_comm, Finset.sum_div]

theorem uniformColorMean_coloredIdealMoment (hj : 0 < j) (μ : Fin T → ℝ) :
    uniformColorMean (fun c : Fin T → Fin j => coloredIdealMoment c μ) =
      ((j.factorial : ℝ)/(j : ℝ)^j) * ((j.factorial : ℝ)/(Real.sqrt T)^j) *
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin T))).filter (fun I => I.card = j), ∏ t ∈ I, μ t := by
  unfold coloredIdealMoment
  rw [colorMean_const_mul, uniformColorMean_linear_products hj μ]
  ring

theorem uniformColorMean_coloredProjection_avgMask (Q : Channel T) (hj : 0 < j) :
    uniformColorMean (fun c : Fin T → Fin j => uniformMean (fun r =>
      walshCoeff (fun b => projectionMoment (Q.weight (coloredRow c r b))
        (rowProjection (fairDirection r)) j) Finset.univ)) =
      ((j.factorial : ℝ)/(j : ℝ)^j) * ((j.factorial : ℝ)/(Real.sqrt T)^j) *
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin T))).filter (fun I => I.card = j),
          (averagedMask Q).moment I := by
  let S := (Finset.univ : Finset (Finset (Fin T))).filter (fun I => I.card = j)
  let q := averagedMask Q
  let A := (j.factorial : ℝ)/(j : ℝ)^j
  let s := (Real.sqrt T)^j
  simp only [uniformMean_coloredProjection_avgMask, colorMean_const_mul, colorMean_finset_sum,
    uniformColorMean_linear_products hj]
  change (j.factorial : ℝ) * (∑ u, q.weight u * (A*((∑ I ∈ S, walshChar I u)/s))) =
    A*((j.factorial : ℝ)/s)*(∑ I ∈ S, q.moment I)
  have he (u : Row T) :
      q.weight u * (A*((∑ I ∈ S, walshChar I u)/s)) =
        A/s * ∑ I ∈ S, q.weight u * walshChar I u := by rw [← Finset.mul_sum]; ring
  simp only [he, ← Finset.mul_sum]
  have hh : (∑ u, q.weight u * ∑ I ∈ S, walshChar I u) = ∑ I ∈ S, q.moment I := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    rfl
  rw [hh]
  ring

theorem full_coloredMoment_average_identity (Q : Channel T) (μ : Fin T → ℝ) (hj : 0 < j) :
    uniformColorMean (fun c : Fin T → Fin j => uniformMean (fun r =>
      walshCoeff (fun b => projectionMoment (Q.weight (coloredRow c r b))
        (rowProjection (fairDirection r)) j) Finset.univ - coloredIdealMoment c μ)) =
      ((j.factorial : ℝ)/(j : ℝ)^j) * scaledMixedMomentGap Q μ j := by
  have hC (c : Fin T → Fin j) :
      uniformMean (fun r =>
        walshCoeff (fun b => projectionMoment (Q.weight (coloredRow c r b))
          (rowProjection (fairDirection r)) j) Finset.univ - coloredIdealMoment c μ) =
      uniformMean (fun r => walshCoeff
        (fun b => projectionMoment (Q.weight (coloredRow c r b))
          (rowProjection (fairDirection r)) j) Finset.univ) - coloredIdealMoment c μ := by
    have hcard : (Fintype.card (Row T) : ℝ) ≠ 0 := by rw [cube_card]; positivity
    simp only [uniformMean, Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_div_cancel_left₀ _ hcard]
  have he : uniformColorMean (fun c : Fin T → Fin j =>
      uniformMean (fun r => walshCoeff
        (fun b => projectionMoment (Q.weight (coloredRow c r b))
          (rowProjection (fairDirection r)) j) Finset.univ) - coloredIdealMoment c μ) =
      uniformColorMean (fun c : Fin T → Fin j => uniformMean (fun r => walshCoeff
        (fun b => projectionMoment (Q.weight (coloredRow c r b))
          (rowProjection (fairDirection r)) j) Finset.univ)) -
      uniformColorMean (fun c : Fin T → Fin j => coloredIdealMoment c μ) := by
    simp only [uniformColorMean, Finset.sum_sub_distrib, sub_div]
  simp only [hC, he, uniformColorMean_coloredProjection_avgMask Q hj,
    uniformColorMean_coloredIdealMoment hj μ, scaledMixedMomentGap, Finset.sum_sub_distrib]
  ring

end Paper

