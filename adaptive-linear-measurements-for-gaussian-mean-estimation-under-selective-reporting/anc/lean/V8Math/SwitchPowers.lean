import V8Math.GroupSwitch

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem switchT_slice (v : ℝ) : FourthLp (switchT v) planeG := by
  unfold switchT
  by_cases hv : |v| ≤ 1/2
  · simp only [ite_eq_left hv]
    exact (FourthLp.const (capScore 4 v)).add ((capScore_fourLp 2).comp measurePreserving_snd)
  · simp only [ite_eq_right hv]
    exact (capH_four_lp v).comp measurePreserving_fst

theorem switchT_first (v : ℝ) : (∫ p, switchT v p ∂planeG) = capScore 4 v := by
  unfold switchT
  by_cases hv : |v| ≤ 1/2
  · simp only [ite_eq_left hv]
    have hi := ((capScore_fourLp 2).comp (measurePreserving_snd (μ := standardG))).integrable
    rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,
      integral_fun_snd (capScore 2),capScore_mean,smul_zero,add_zero]
  · simp only [ite_eq_right hv]
    rw [integral_fun_fst (capH v),capH_mean,probReal_univ,one_smul]

theorem switchT_second (v : ℝ) :
    (∫ p, switchT v p ^ 2 ∂planeG) =
      (∫ x, capH v x ^ 2 ∂standardG) +
      windowSet.indicator (fun u => pairScoreVariance-capW u) v := by
  unfold switchT
  by_cases hv : |v| ≤ 1/2
  · simp only [ite_eq_left hv]
    rw [indicator_of_mem ((mem_windowSet _).mpr hv),
      independent_square (memLp_const (μ := standardG) (capScore 4 v))
        (capScore_fourLp 2).second (capScore_mean 2),integral_const,probReal_univ,one_smul,
      capH_second,capScore_two_second]
    ring
  · simp only [ite_eq_right hv]
    rw [indicator_of_notMem (mt (mem_windowSet _).mp hv),add_zero,
      integral_fun_fst (fun x => capH v x ^ 2),probReal_univ,one_smul]

theorem switchT_fourth (v : ℝ) :
    (∫ p, switchT v p ^ 4 ∂planeG) ≤
      (∫ x, capH v x ^ 4 ∂standardG) + windowSet.indicator (fun _ => capFourthExact) v +
      6*pairScoreVariance * (capScore 4 v ^ 2) := by
  unfold switchT
  by_cases hv : |v| ≤ 1/2
  · simp only [ite_eq_left hv]
    rw [indicator_of_mem ((mem_windowSet _).mpr hv),
      independent_fourth (FourthLp.const (P := standardG) (capScore 4 v))
        (capScore_fourLp 2) (capScore_mean 2) (capScore_cube_mean 2),
      integral_const,integral_const,probReal_univ,one_smul,one_smul,capScore_fourth_exact,
      capScore_two_second]
    linarith only [capH_jensen v]
  · simp only [ite_eq_right hv]
    rw [indicator_of_notMem (mt (mem_windowSet _).mp hv),add_zero,
      integral_fun_fst (fun x => capH v x ^ 4),probReal_univ,one_smul]
    have hp : 0 ≤ pairScoreVariance := by linarith only [pairScoreVariance_sharp]
    exact le_add_of_nonneg_right (by positivity)

end
end V8.RealModel
