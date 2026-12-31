import V8Math.MillGrowth

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def millOmitted := {x : ℝ | 10 < |x|}.indicator (fun x => (|x|+6)^2+36)

theorem millOmitted_meas : Measurable millOmitted := by
  unfold millOmitted
  exact Measurable.indicator (by fun_prop) (measurableSet_lt measurable_const continuous_id'.abs.measurable)

theorem millOmitted_nonneg (x : ℝ) : 0 ≤ millOmitted x := by
  rw [millOmitted,indicator];split <;> positivity

theorem millOmitted_upper (x : ℝ) :
    millOmitted x ≤ 3*(halfSquare 10 x+halfSquare 10 (-x)) := by
  by_cases h : 10 < |x|
  · rw [millOmitted,indicator_of_mem (show x ∈ {y : ℝ | 10 < |y|} from h)]
    have he : (|x|+6)^2+36 ≤ 3*x^2 := by nlinarith [sq_abs x]
    rcases lt_abs.mp h with hl|hl
    · rw [show halfSquare 10 x = x^2 from indicator_of_mem (mem_Ioi.mpr hl) _]
      linarith only [halfSquare_nonneg 10 (-x),he]
    rw [show halfSquare 10 (-x) = (-x)^2 from indicator_of_mem
      (mem_Ioi.mpr (by linarith : 10 < -x)) _,neg_sq]
    linarith only [halfSquare_nonneg 10 x,he]
  rw [millOmitted,indicator_of_notMem (show x ∉ {y : ℝ | 10 < |y|} from h)]
  exact mul_nonneg (by norm_num) (add_nonneg (halfSquare_nonneg _ _) (halfSquare_nonneg _ _))

theorem mill_half_square_tiny : (∫ x, halfSquare 10 x ∂standardG) ≤ 1/10^18 := by
  have hq : Q 10 ≤ phi 10 := by linarith only [mills 10,Q_pos 10]
  have hp : phi 10 ≤ exp (-50) := by
    have hv : phi 10 = phi 0*exp (-50) := by rw [phi_eq,phi_eq];norm_num
    rw [hv]
    exact mul_le_of_le_one_left (exp_pos _).le (by linarith only [capBiasUnit_density,biasUnit_upper])
  have hh : (2.7:ℝ)^50 ≤ exp 50 := by
    calc
      _ ≤ (exp 1)^50 := pow_le_pow_left₀ (by norm_num)
        (by linarith only [Real.exp_one_gt_d9]) _
      _ = _ := by rw [← Real.exp_natCast_mul];norm_num
  rw [Real.exp_neg] at hp
  rw [halfSquare_mean]
  linarith only [hq,hp,inv_anti₀ (by norm_num) hh]

theorem mill_omitted : MeanCeiling standardG millOmitted (1/10^17) := by
  have hn : MeasurePreserving (fun z : ℝ => -z) standardG standardG := standardG_neg_preserve
  have hi : MeanCeiling standardG (halfSquare 10) (1/10^18) :=
    ⟨halfSquare_int _,mill_half_square_tiny⟩
  have hj : MeanCeiling standardG (fun x => halfSquare 10 (-x)) (1/10^18) :=
    ⟨hn.integrable_comp_of_integrable hi.int,by rw [← preserved_integral hn (halfSquare_meas 10)];exact hi.bound⟩
  have hu := ((hi.add hj).scale (by norm_num : (0:ℝ) ≤ 3)).relax
    (by norm_num : (3:ℝ)*(1/10^18+1/10^18) ≤ 1/10^17)
  exact hu.dominate millOmitted_meas (fun x => by
    rw [abs_of_nonneg (millOmitted_nonneg x)];exact millOmitted_upper x)

end
end V8.RealModel
