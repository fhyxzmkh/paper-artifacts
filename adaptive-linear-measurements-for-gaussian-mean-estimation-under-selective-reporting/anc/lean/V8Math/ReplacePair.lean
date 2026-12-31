import V8Math.MixedGroups
import V8Math.ReplaceOne

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def reportStep (k : ℕ) (last : Bool) (ε r : ℝ) :=
  if k = 1 then stepCost (firstRate last) 0 ε r else stepCost 6.4 0.64 ε r

variable {P Q R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] {h : ℝ → ℝ} {ε t : ℝ} {k : ℕ}

theorem replace_one (hh : BandShape h) (he : 0 < ε) (hu : ε ≤ 0.01)
    (hp : DensityCeiling P standardG 1.01) (hq : DensityCeiling Q standardG (1.01^2))
    (hr : DensityCeiling R standardG (1.01^2)) (ht : |t| ≤ 0.021)
    (last : Bool) (hk : k=1 ∨ k=2) :
    |placedMoment (mixPairLaw (shapeLaw ε h) P) Q R last t k -
      placedMoment (mixPairLaw (shapeLaw ε signStep) P) Q R last t k| ≤
      reportStep k last ε (shapeBias h) := by
  have he' : ε ∈ Icc (0:ℝ) 1 := ⟨he.le,hu.trans (by norm_num)⟩
  let _ := hh.prob he'
  let _ := sign_shape.prob he'
  have hw : ε ∈ Icc (0:ℝ) 0.01 := ⟨he.le,hu⟩
  rw [placedMoment_int (hh.ceiling hw) hp hq hr last t hk,
    placedMoment_int (sign_shape.ceiling hw) hp hq hr last t hk]
  have mf : Measurable (fun x => ∫ p, moveT last t x p^k ∂otherLaw P Q R) :=
    (((moveT_joint last t).pow_const k).stronglyMeasurable.integral_prod_right'
      (ν := otherLaw P Q R)).measurable
  unfold reportStep
  rcases hk with rfl|rfl
  · rw [ite_eq_left rfl]
    apply shape_step hh he' he mf le_rfl
    intro x
    simp only [pow_one,zero_mul,add_zero]
    exact moveT_average hp hq hr ht last x
  · rw [ite_eq_right (by norm_num : (2:ℕ) ≠ 1)]
    apply shape_step hh he' he mf (by norm_num)
    intro x
    rw [add_comm (6.4*|x|)]
    cases last
    · exact mainSquare_cost hp hq hr ht x
    · exact spareSquare_cost hp hq hr ht x

theorem replace_pair (hh : BandShape h) (he : 0 < ε) (hu : ε ≤ 0.01)
    (hq : DensityCeiling Q standardG (1.01^2)) (hr : DensityCeiling R standardG (1.01^2))
    (ht : |t| ≤ 0.021) (last : Bool) (hk : k=1 ∨ k=2) :
    |placedMoment (rawPairLaw (shapeLaw ε h)) Q R last t k -
      placedMoment (rawPairLaw (shapeLaw ε signStep)) Q R last t k| ≤
      2*reportStep k last ε (shapeBias h) := by
  have he' : ε ∈ Icc (0:ℝ) 1 := ⟨he.le,hu.trans (by norm_num)⟩
  let _ := hh.prob he'
  let _ := sign_shape.prob he'
  have hw : ε ∈ Icc (0:ℝ) 0.01 := ⟨he.le,hu⟩
  have h1 := replace_one hh he hu (hh.ceiling hw) hq hr ht last hk
  have h2 := replace_one hh he hu (sign_shape.ceiling hw) hq hr ht last hk
  rw [rawPair_swap (shapeLaw ε signStep) (shapeLaw ε h)] at h1
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

end
end V8.RealModel
