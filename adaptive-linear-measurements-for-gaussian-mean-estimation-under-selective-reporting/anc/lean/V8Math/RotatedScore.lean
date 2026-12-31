import V8Math.IndependentPowers
import V8Math.ComplexPairRows

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

abbrev planeG := standardG.prod standardG
def pairH (p : ℝ × ℝ) := capScore 2 p.1 + capScore 2 p.2

theorem capScore_four_centered : (∫ x, x*capScore 4 x ∂standardG) = 0 := by
  have h : |sumCorr 4| ≤ 0.8 := (sumCorr_small (by norm_num)).le
  have he (x : ℝ) : x*capScore 4 x =
      (4*capBiasUnit*sumCorr 4)*x^2 - 4*(x*smoothSign 0 (sumCorr 4) x) := by
    rw [capScore_formula (by norm_num)]
    norm_num
    ring
  have hi : Integrable (fun x => x*smoothSign 0 (sumCorr 4) x) standardG :=
    standardG_memLp.integrable_mul (smoothSign_lp _ _)
  simp_rw [he]
  rw [integral_sub (standardG_memLp.integrable_sq.const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul,standardG_second,smoothSign_first h]
  ring

theorem halfNoise_eq_div : halfNoise = 1/√2 := by
  rw [halfNoise,Real.sqrt_div zero_le_one,Real.sqrt_one]

theorem capH_rotate (p : ℝ × ℝ) :
    pairH (planeRotate halfNoise halfNoise p) = capH p.1 p.2 := by
  simp only [pairH,planeRotate,capH,halfNoise_eq_div]
  congr 2 <;> ring

theorem capH_plane_lp : FourthLp (Function.uncurry capH) planeG := by
  have hi : FourthLp pairH planeG := ((capScore_fourLp 2).comp measurePreserving_fst).add
    ((capScore_fourLp 2).comp measurePreserving_snd)
  rw [show Function.uncurry capH = fun p => pairH (planeRotate halfNoise halfNoise p)
    from funext fun p => (capH_rotate p).symm]
  exact hi.comp (planeRotate_preserving halfNoise_rotation)

theorem capH_plane_power (k : ℕ) :
    (∫ p, capH p.1 p.2 ^ k ∂planeG) = ∫ p, pairH p ^ k ∂planeG := by
  have hm : Measurable pairH := ((capScore_continuous 2).measurable.comp measurable_fst).add
    ((capScore_continuous 2).measurable.comp measurable_snd)
  rw [preserved_integral (planeRotate_preserving halfNoise_rotation) (hm.pow_const k)]
  simp_rw [capH_rotate]

theorem capH_plane_two : (∫ p, capH p.1 p.2 ^ 2 ∂planeG) = 2*pairScoreVariance := by
  rw [capH_plane_power]
  unfold pairH
  rw [independent_square (capScore_fourLp 2).second (capScore_fourLp 2).second
    (capScore_mean 2),capScore_two_second,two_mul]

theorem capH_plane_four : (∫ p, capH p.1 p.2 ^ 4 ∂planeG) =
    2*capFourthExact + 6*pairScoreVariance^2 := by
  rw [capH_plane_power]
  unfold pairH
  rw [independent_fourth (capScore_fourLp 2) (capScore_fourLp 2)
    (capScore_mean 2) (capScore_cube_mean 2),capScore_two_second,capScore_fourth_exact]
  ring

theorem capH_four_lp (v : ℝ) : FourthLp (capH v) standardG := by
  have h : FourthLp (fun x => capH v x - capScore 4 v) standardG :=
    FourthLp.of_bound ⟨8,by norm_num,capH_deviation v⟩
      ((show Continuous (capH v) by
        simpa only [Function.comp_def,Function.uncurry_apply_pair] using
          capH_cont.comp (show Continuous (fun x : ℝ => (v,x)) by fun_prop)).measurable.sub
        measurable_const)
  simpa only [sub_add_cancel] using h.add (FourthLp.const (capScore 4 v))

theorem capH_jensen (v : ℝ) :
    capScore 4 v ^ 4 ≤ ∫ x, capH v x ^ 4 ∂standardG := by
  rw [← capH_mean]
  exact fourth_jensen (capH_four_lp v)

end
end V8.RealModel
