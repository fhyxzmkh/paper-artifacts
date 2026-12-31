import V8Math.OrderCenter

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

def centeredHit (τ x : ℝ) := cutHit τ x - τ

theorem centeredHit_meas (τ : ℝ) : Measurable (centeredHit τ) := (cutHit_meas τ).sub_const _

theorem centeredHit_bound {τ : ℝ} (ht : τ ∈ Icc (0:ℝ) 1) (x : ℝ) :
    |centeredHit τ x| ≤ 1 := by
  unfold centeredHit
  rw [abs_le]
  constructor <;> linarith [(cutHit_bounds τ x).1,(cutHit_bounds τ x).2,ht.1,ht.2]

theorem centeredHit_lp {τ : ℝ} (ht : τ ∈ Icc (0:ℝ) 1) :
    FourthLp (centeredHit τ) uniformCoin :=
  FourthLp.of_bound ⟨1,zero_le_one,centeredHit_bound ht⟩ (centeredHit_meas τ)

theorem centeredHit_mean {τ : ℝ} (ht : τ ∈ Icc (0:ℝ) 1) :
    (∫ x, centeredHit τ x ∂uniformCoin) = 0 := by
  have hi : Integrable (cutHit τ) uniformCoin :=
    Integrable.of_bound (cutHit_meas τ).aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (cutHit_bounds τ x).1];exact (cutHit_bounds τ x).2)
  unfold centeredHit
  rw [integral_sub hi (integrable_const _),cutHit_mean ht.1 ht.2,
    integral_const,probReal_univ,one_smul,sub_self]

theorem centeredHit_second {τ : ℝ} (ht : τ ∈ Icc (0:ℝ) 1) :
    (∫ x, centeredHit τ x^2 ∂uniformCoin) ≤ τ := by
  have hi : Integrable (cutHit τ) uniformCoin :=
    Integrable.of_bound (cutHit_meas τ).aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (cutHit_bounds τ x).1];exact (cutHit_bounds τ x).2)
  have e (x : ℝ) : centeredHit τ x^2 = (1-2*τ)*cutHit τ x+τ^2 := by
    unfold centeredHit cutHit Set.indicator
    split <;> ring
  simp_rw [e]
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,cutHit_mean ht.1 ht.2,
    integral_const,probReal_univ,one_smul]
  nlinarith [sq_nonneg τ]

theorem centeredHit_four {τ : ℝ} (ht : τ ∈ Icc (0:ℝ) 1) :
    (∫ x, centeredHit τ x^4 ∂uniformCoin) ≤ τ := by
  apply le_trans _ (centeredHit_second ht)
  apply integral_mono (centeredHit_lp ht).int_four (centeredHit_lp ht).second.integrable_sq
  intro x
  have h := pow_le_pow_left₀ (abs_nonneg _) (centeredHit_bound ht x) 2
  rw [sq_abs,one_pow] at h
  dsimp only
  rw [show centeredHit τ x^4 = (centeredHit τ x^2)^2 by ring,sq]
  exact mul_le_of_le_one_right (sq_nonneg _) h

end Ranks

end
end V8.RealModel
