import V8Math.MillMixed

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def millMoveCost (j : ℕ) (last : Bool) (r : ℝ) :=
  if j=1 then 0.012*((if last then 0.23/0.038 else millPairFirst)*(capBiasUnit*(1-r)))
  else 0.012*((if last then 8/0.038 else millPairSecond)*(capBiasUnit*(1-r))+2*(1/10^17))

variable {h : ℝ → ℝ} {t : ℝ} {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {j : ℕ}

theorem mill_replace_member (hh : BandShape h) (hp : MillLaw P) (hq : MillLaw Q)
    (ht : |t| ≤ 0.022) (hj : j=1 ∨ j=2) :
    |millMoment (shapeLaw 0.012 h) P Q t j - millMoment (shapeLaw 0.012 signStep) P Q t j| ≤
      millMoveCost j false (shapeBias h) := by
  let _ := hh.prob mill_band
  let _ := sign_shape.prob mill_band
  rw [millMoment_fst hh.mill hp hq t hj,millMoment_fst sign_shape.mill hp hq t hj]
  have hm := millSlice_marginal P Q t j
  rcases hj with rfl|rfl
  · simp only [pow_one] at hm ⊢
    exact mill_shape_first hh hm (L := millPairFirst) (fun x => by
      simpa only [sub_zero] using mill_pair_first hp hq ht x 0)
  apply mill_shape_second hh hm (L := millPairSecond) (by unfold millPairSecond;positivity)
  · intro x hx
    simpa only [sub_zero] using mill_pair_second hp hq ht hx (by norm_num : |(0:ℝ)| ≤ 10)
  intro x
  rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact mill_envelope_sq hp hq x (millSlice_meas _ _) (fun p => mill_growth_coarse ht x p.1 p.2)

theorem mill_replace_spare (hh : BandShape h) (hp : MillLaw P) (hq : MillLaw Q)
    (ht : |t| ≤ 0.022) (hj : j=1 ∨ j=2) :
    |millMoment P Q (shapeLaw 0.012 h) t j - millMoment P Q (shapeLaw 0.012 signStep) t j| ≤
      millMoveCost j true (shapeBias h) := by
  let _ := hh.prob mill_band
  let _ := sign_shape.prob mill_band
  rw [millMoment_last hp hq hh.mill t hj,millMoment_last hp hq sign_shape.mill t hj]
  have hm := spareSlice_marginal P Q t j
  rcases hj with rfl|rfl
  · simp only [pow_one] at hm ⊢
    exact mill_shape_first hh hm (L := 0.23/0.038) (fun x => by
      simpa only [sub_zero] using mill_spare_first hp hq ht x 0)
  apply mill_shape_second hh hm (L := 8/0.038) (by norm_num)
  · exact fun _ hx => mill_spare_second hp hq ht hx
  intro x
  rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  apply mill_envelope_sq hp hq x (spareSlice_meas _ _)
  intro p
  unfold spareSlice
  linarith only [mill_growth_coarse ht p.1 p.2 x]

theorem mill_replace_sum (hh : BandShape h) (ht : |t| ≤ 0.022) (hj : j=1 ∨ j=2) :
    |(∫ p, millAt t p^j ∂gainLaw 0.012 h)-(∫ p, millAt t p^j ∂gainLaw 0.012 signStep)| ≤
      2*millMoveCost j false (shapeBias h)+millMoveCost j true (shapeBias h) := by
  let _ := hh.prob mill_band
  let _ := sign_shape.prob mill_band
  have h₁ := mill_replace_member hh hh.mill hh.mill ht hj
  have h₂ := mill_replace_member hh sign_shape.mill hh.mill ht hj
  have h₃ := mill_replace_spare hh sign_shape.mill sign_shape.mill ht hj
  rw [millMoment_swap (shapeLaw 0.012 signStep) (shapeLaw 0.012 h)] at h₁
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂)) h₃)

end
end V8.RealModel
