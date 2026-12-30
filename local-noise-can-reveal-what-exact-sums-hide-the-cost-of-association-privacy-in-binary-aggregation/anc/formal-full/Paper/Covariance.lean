import Paper.Feedback
import Paper.Experiment

set_option autoImplicit false

namespace Paper

section Moments

variable {α : Type*} [Fintype α]

private noncomputable def mean (p f : α → ℝ) : ℝ := ∑ a, p a * f a

noncomputable def covariance (p f g : α → ℝ) : ℝ :=
  mean p (fun a => f a * g a) - mean p f * mean p g

private noncomputable def pairWeight (p : α → ℝ) (z : α × α) : ℝ := p z.1 * p z.2

private noncomputable def pairMoment (p f g : α → ℝ) : ℝ :=
  mean (pairWeight p) (fun z => f z.1 * g z.2)

private theorem pairMoment_eq (p f g : α → ℝ) :
    pairMoment p f g = mean p f * mean p g := by
  unfold pairMoment mean
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  unfold pairWeight
  ring

private theorem mean_one (p : α → ℝ) (hp : ∑ a, p a = 1) : mean p (fun _ => 1) = 1 := by
  simp [mean, hp]

private theorem mean_pairLinear (p f : α → ℝ) (hp : ∑ a, p a = 1) (a b : ℝ) :
    mean (pairWeight p) (fun z => a * f z.1 + b * f z.2) = (a + b) * mean p f := by
  calc
    _ = a * pairMoment p f (fun _ => 1) + b * pairMoment p (fun _ => 1) f := by
      simp only [mean, pairMoment, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by simp only [pairMoment_eq, mean_one p hp, mul_one, one_mul, add_mul]

private theorem mean_pairBilinear (p f g : α → ℝ) (hp : ∑ a, p a = 1) (a b c d : ℝ) :
    mean (pairWeight p) (fun z => (a * f z.1 + b * f z.2) * (c * g z.1 + d * g z.2)) =
      (a * c + b * d) * mean p (fun z => f z * g z) +
        (a * d + b * c) * (mean p f * mean p g) := by
  calc
    _ = a * c * pairMoment p (fun z => f z * g z) (fun _ => 1) +
          a * d * pairMoment p f g + b * c * pairMoment p g f +
          b * d * pairMoment p (fun _ => 1) (fun z => f z * g z) := by
      simp only [mean, pairMoment, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by
      simp only [pairMoment_eq, mean_one p hp, mul_one, one_mul]
      ring

theorem covariance_linear_pair (p f g : α → ℝ) (hp : ∑ a, p a = 1) (a b c d : ℝ) :
    covariance (pairWeight p) (fun z => a * f z.1 + b * f z.2)
      (fun z => c * g z.1 + d * g z.2) = (a * c + b * d) * covariance p f g := by
  simp only [covariance, mean_pairLinear p _ hp, mean_pairBilinear p f g hp]
  ring

end Moments

/-- Raw data with two complementary rows. If aligned is false the second column is reversed. -/
def exampleInput (aligned : Bool) : Matrix 2 2 :=
  fun i t => Bool.xor (decide (i = 0)) ((!aligned) && decide (t = 1))

theorem exampleInput_sameCounts : counts (exampleInput true) = counts (exampleInput false) := by
  decide

private def realSignSum (y : Matrix 2 2) (t : Fin 2) : ℝ :=
  sign (y 0 t) + sign (y 1 t)

theorem realSignSum_eq (y : Matrix 2 2) (t : Fin 2) :
    realSignSum y t = (signSums y t : ℝ) := by
  rw [signSums, Fin.sum_univ_two, Int.cast_add]
  unfold realSignSum sign
  cases y 0 t <;> cases y 1 t <;> norm_num

private def exampleRows : Row 2 × Row 2 ≃ Matrix 2 2 where
  toFun p := Fin.cons p.1 (fun _ => p.2)
  invFun u := (u 0, u 1)
  left_inv p := by simp
  right_inv u := by
    funext i
    fin_cases i <;> rfl

private theorem covariance_output_eq_pair (q : MaskLaw 2) (x : Matrix 2 2) :
    covariance (outputWeight q.channel x) (fun y => realSignSum y 0) (fun y => realSignSum y 1) =
      covariance (pairWeight q.weight)
        (fun z => sign (x 0 0) * sign (z.1 0) + sign (x 1 0) * sign (z.2 0))
        (fun z => sign (x 0 1) * sign (z.1 1) + sign (x 1 1) * sign (z.2 1)) := by
  let e := exampleRows.trans ((maskMatrix_involutive x).toPerm (maskMatrix x))
  have hw (z : Row 2 × Row 2) : outputWeight q.channel x (e z) = pairWeight q.weight z := by
    change (∏ i, q.weight (maskMatrix x (maskMatrix x (exampleRows z)) i)) = _
    rw [maskMatrix_involutive x (exampleRows z), Fin.prod_univ_two]
    rfl
  have hs (z : Row 2 × Row 2) (t : Fin 2) : realSignSum (e z) t =
      sign (x 0 t) * sign (z.1 t) + sign (x 1 t) * sign (z.2 t) := by
    change sign (maskWith (x 0) z.1 t) + sign (maskWith (x 1) z.2 t) = _
    simp only [sign_maskWith]
  have hm (f : Matrix 2 2 → ℝ) :
      mean (outputWeight q.channel x) f = mean (pairWeight q.weight) (fun z => f (e z)) := by
    unfold mean
    exact (Fintype.sum_equiv e _ _ (fun z => by rw [hw])).symm
  simp only [covariance, hm, hs]

theorem exampleInput_covariances (q : MaskLaw 2) :
    let ρ := covariance q.weight (fun u => sign (u 0)) (fun u => sign (u 1))
    covariance (outputWeight q.channel (exampleInput true))
      (fun y => (signSums y 0 : ℝ)) (fun y => (signSums y 1 : ℝ)) = 2 * ρ ∧
    covariance (outputWeight q.channel (exampleInput false))
      (fun y => (signSums y 0 : ℝ)) (fun y => (signSums y 1 : ℝ)) = -2 * ρ := by
  simp only [← realSignSum_eq, covariance_output_eq_pair]
  have hsign (b : Bool) (i t : Fin 2) :
      sign (exampleInput b i t) = if i = 0 ↔ b = true ∨ t = 0 then 1 else -1 := by
    cases b <;> fin_cases i <;> fin_cases t <;> norm_num [exampleInput, sign]
  constructor
  · rw [covariance_linear_pair q.weight (fun u => sign (u 0)) (fun u => sign (u 1)) q.mass
      (sign (exampleInput true 0 0)) (sign (exampleInput true 1 0))
      (sign (exampleInput true 0 1)) (sign (exampleInput true 1 1))]
    norm_num [hsign]
  · rw [covariance_linear_pair q.weight (fun u => sign (u 0)) (fun u => sign (u 1)) q.mass
      (sign (exampleInput false 0 0)) (sign (exampleInput false 1 0))
      (sign (exampleInput false 0 1)) (sign (exampleInput false 1 1))]
    norm_num [hsign]

end Paper