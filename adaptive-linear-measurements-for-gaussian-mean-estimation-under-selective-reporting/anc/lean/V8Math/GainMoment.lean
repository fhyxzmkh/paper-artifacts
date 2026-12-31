import V8Math.GainInfo

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem gainSwitch_fourth (v : ℝ) :
    (∫ p, gainSwitch v p^4 ∂planeG) ≤
    ∫ p, (gainH v p.1+rawSignScore p.2)^4 ∂planeG := by
  rw [independent_fourth (gainH_four v) raw_score_fourLp rawSignScore_mean raw_score_cube]
  have h2 : 0 ≤ ∫ x, rawSignScore x^2 ∂standardG := integral_nonneg (fun _ => sq_nonneg _)
  unfold gainSwitch
  by_cases hv : signVariance < splitGain v
  · simp only [ite_eq_left hv]
    rw [integral_fun_fst (fun x => gainH v x^4),probReal_univ,one_smul]
    have h4 : 0 ≤ ∫ x, rawSignScore x^4 ∂standardG :=
      integral_nonneg (fun x => show (0:ℝ) ≤ rawSignScore x^4 by positivity)
    have hs : 0 ≤ ∫ x, gainH v x^2 ∂standardG := integral_nonneg (fun _ => sq_nonneg _)
    exact (le_add_of_nonneg_right h4).trans (le_add_of_nonneg_right (by positivity))
  · simp only [ite_eq_right hv]
    rw [independent_fourth (FourthLp.const (P := standardG) (gainMean v))
      raw_score_fourLp rawSignScore_mean raw_score_cube,integral_const,integral_const,
      probReal_univ,one_smul,one_smul,gainH_second]
    have hj := fourth_jensen (gainH_four v)
    rw [gainH_mean] at hj
    linarith only [hj,mul_nonneg (splitGain_nonneg v) h2]

theorem gainT_fourth : (∫ p, gainT p^4 ∂groupG) ≤ 4 := by
  have hi : Integrable (fun p : Group3 => gainSwitch p.1 p.2^4) groupG := gainSwitch_four.int_four
  have hj : Integrable (fun p : Group3 => (gainH p.1 p.2.1+rawSignScore p.2.2)^4) groupG :=
    (gainFull_four.comp turnPair_preserving).int_four
  apply le_trans _ gainFull_fourth
  rw [preserved_integral turnPair_preserving (gainT_meas.pow_const (4:ℕ)),
      preserved_integral turnPair_preserving (gainFull_meas.pow_const (4:ℕ))]
  simp_rw [gainT_rotate,gainFull_rotate]
  rw [integral_prod _ hi,integral_prod _ hj]
  exact integral_mono hi.integral_prod_left hj.integral_prod_left gainSwitch_fourth

end
end V8.RealModel
