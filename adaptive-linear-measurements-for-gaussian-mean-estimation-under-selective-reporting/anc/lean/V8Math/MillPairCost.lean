import V8Math.MillJumpCost

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def millPairFirst : ℝ := 1/0.038+4*0.405*3
def millPairSecond : ℝ := 2*3.86/0.038+2*0.8*13+4*0.405*(3.86^2+4.86^2)

variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {t x u : ℝ}

theorem mill_pair_first (hp : MillLaw P) (hq : MillLaw Q) (ht : |t| ≤ 0.022) (x u : ℝ) :
    |(∫ p, millSlice t x p ∂P.prod Q)-(∫ p, millSlice t u p ∂P.prod Q)| ≤ millPairFirst*|x-u| := by
  have hh := ((MeanCeiling.const Q 2).add (mill_spare_cost hq ht)).restricted
    (by norm_num) (millCuts_meas _ _ _) (millCuts_cost hp t x u)
  have hi := (MeanCeiling.const (P.prod Q) (1/0.038*|x-u|)).add hh
  apply (hi.diff ((millSlice_lp hp hq t x).integrable (by norm_num))
    ((millSlice_lp hp hq t u).integrable (by norm_num)) (fun p => mill_first_motion t x u p.1 p.2)).trans
  unfold millPairFirst
  exact le_of_eq (by ring)

theorem mill_pair_second (hp : MillLaw P) (hq : MillLaw Q) (ht : |t| ≤ 0.022)
    (hx : |x| ≤ 10) (hu : |u| ≤ 10) :
    |(∫ p, millSlice t x p^2 ∂P.prod Q)-(∫ p, millSlice t u p^2 ∂P.prod Q)| ≤
      millPairSecond*|x-u| := by
  have hh := (mill_jump_cost hq ht).restricted (by norm_num) (millCuts_meas _ _ _) (millCuts_cost hp t x u)
  have hi := ((mill_next_cost hp hq ht hx).add (mill_next_cost hp hq ht hu)).scale
    (by positivity : 0 ≤ 0.8*|x-u|)
  have hj := ((MeanCeiling.const (P.prod Q) (2*3.86/0.038*|x-u|)).add hi).add hh
  apply (hj.diff (millSlice_lp hp hq t x).integrable_sq (millSlice_lp hp hq t u).integrable_sq
    (fun p => mill_second_motion t x u p.1 p.2)).trans
  unfold millPairSecond
  exact le_of_eq (by ring)

theorem mill_pair_constants :
    2*millPairFirst+0.23/0.038 < 69 ∧ 2*millPairSecond+8/0.038 < 800 := by
  norm_num [millPairFirst,millPairSecond]

end
end V8.RealModel
