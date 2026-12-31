import V8Math.MillShapeCost
import V8Math.MixedGroups

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def millMoment (P Q R : Measure ℝ) (t : ℝ) (j : ℕ) :=
  ∫ p, millAt t p^j ∂groupLaw P Q R

variable {P Q R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  [IsProbabilityMeasure R] {t : ℝ} {j : ℕ}

theorem millMoment_swap (P Q R : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (t : ℝ) (j : ℕ) : millMoment P Q R t j = millMoment Q P R t j := by
  have h₁ := (measurePreserving_prodAssoc P Q R).symm
  have h₂ := (Measure.measurePreserving_swap (μ := P) (ν := Q)).prod (MeasurePreserving.id R)
  have hp : MeasurePreserving (fun p : Group3 => (p.2.1,p.1,p.2.2))
      (groupLaw P Q R) (groupLaw Q P R) :=
    (measurePreserving_prodAssoc Q P R).comp (h₂.comp h₁)
  rw [millMoment,millMoment,preserved_integral hp ((millAt_meas t).pow_const j)]
  exact integral_congr_ae (ae_of_all _ fun p => congrArg (fun v => v^j) (millAt_exchange t _ _ _))

theorem millMoment_int (hp : MillLaw P) (hq : MillLaw Q) (hr : MillLaw R) (hj : j=1 ∨ j=2) :
    Integrable (fun p => millAt t p^j) (groupLaw P Q R) := by
  have h := mill_group_lp hp hq hr t
  rcases hj with rfl|rfl
  · simp only [pow_one];exact h.integrable (by norm_num)
  exact h.integrable_sq

theorem millMoment_fst (hp : MillLaw P) (hq : MillLaw Q) (hr : MillLaw R) (t : ℝ) (hj : j=1 ∨ j=2) :
    millMoment P Q R t j = ∫ x, ∫ p, millSlice t x p^j ∂Q.prod R ∂P := by
  rw [millMoment,integral_prod _ (millMoment_int hp hq hr hj)]
  rfl

theorem millMoment_last (hp : MillLaw P) (hq : MillLaw Q) (hr : MillLaw R) (t : ℝ) (hj : j=1 ∨ j=2) :
    millMoment P Q R t j = ∫ v, ∫ p, spareSlice t v p^j ∂P.prod Q ∂R := by
  have hs : MeasurePreserving groupCycle (groupLaw R P Q) (groupLaw P Q R) := groupCycle_mixed
  have ht : Integrable (fun p => millAt t (groupCycle p)^j) (groupLaw R P Q) :=
    hs.integrable_comp_of_integrable (millMoment_int hp hq hr hj)
  rw [millMoment,preserved_integral hs ((millAt_meas t).pow_const j),integral_prod _ ht]
  rfl

theorem millSlice_marginal (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (t : ℝ) (j : ℕ) : Measurable (fun x => ∫ p, millSlice t x p^j ∂P.prod Q) :=
  (((millAt_meas t).pow_const j).stronglyMeasurable.integral_prod_right' (ν := P.prod Q)).measurable

theorem spareSlice_marginal (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (t : ℝ) (j : ℕ) : Measurable (fun x => ∫ p, spareSlice t x p^j ∂P.prod Q) :=
  ((((millAt_meas t).comp (show Measurable groupCycle by unfold groupCycle;fun_prop)).pow_const j).stronglyMeasurable.integral_prod_right'
    (ν := P.prod Q)).measurable

end
end V8.RealModel
