import V8Math.GainConditionalMean
import V8Math.FourthBound
import V8Math.PilotSecond

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def gainOffset (ε : ℝ) (h : ℝ → ℝ) := capBiasUnit*ε*shapeBias h
def centerReport (ε : ℝ) (h : ℝ → ℝ) (x : ℝ) := x-gainOffset ε h

variable {ε : ℝ} {h : ℝ → ℝ}

theorem gainOffset_le (hh : BandShape h) (he : 0 ≤ ε) :
    |gainOffset ε h| ≤ 0.8*ε := by
  have hb : capBiasUnit ≤ 0.8 := by nlinarith [biasUnit_bounds.2.1]
  rw [gainOffset,abs_mul,abs_mul,abs_of_nonneg he,abs_of_pos biasUnit_pos]
  exact (mul_le_of_le_one_right (mul_nonneg biasUnit_pos.le he) hh.bias_bound).trans
    (mul_le_mul_of_nonneg_right hb he)

theorem centerReport_meas (ε : ℝ) (h : ℝ → ℝ) : Measurable (centerReport ε h) :=
  measurable_id'.sub_const _

theorem centerReport_mean (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) :
    (∫ x, centerReport ε h x ∂shapeLaw ε h) = 0 := by
  let _ := hh.prob he
  unfold centerReport
  rw [integral_sub ((hh.lp he).integrable (by norm_num)) (integrable_const _),
    hh.mean he,integral_const,probReal_univ,one_smul,gainOffset,sub_self]

theorem centerReport_second (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) :
    (∫ x, centerReport ε h x^2 ∂shapeLaw ε h) ≤ 1+ε := by
  let _ := hh.prob he
  unfold centerReport
  rw [mean_sq_center (hh.lp he),hh.mean he,gainOffset]
  linarith only [hh.second he,sq_nonneg (capBiasUnit*ε*shapeBias h)]

theorem shape_fourLp (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) :
    FourthLp (fun x => x) (shapeLaw ε h) :=
  ⟨hh.lp he,(memLp_two_iff_integrable_sq (measurable_id'.pow_const (2:ℕ)).aestronglyMeasurable).mpr
    (hh.integrable he std_fourLp.square.integrable_sq)⟩

theorem centerReport_bound (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 0.02) :
    FourthBound (shapeLaw ε h) (centerReport ε h) 1.4 := by
  have hu : ε ∈ Icc (0:ℝ) 1 := ⟨he.1,he.2.trans (by norm_num)⟩
  let _ := hh.prob hu
  have hi := (hh.compare hu std_fourLp.int_four (fun x => show (0:ℝ) ≤ x^4 by positivity)).2
  rw [standardG_fourth] at hi
  have hf : FourthBound (shapeLaw ε h) (fun x => x) 1.34 :=
    FourthBound.of_four (shape_fourLp hh hu) (by norm_num) (by linarith [he.2])
  simpa only [centerReport,sub_eq_add_neg] using!
    (hf.add_const (-gainOffset ε h)).relax (show 1.34+|-gainOffset ε h| ≤ 1.4 by
      rw [abs_neg];linarith [gainOffset_le hh he.1,he.2])

theorem centerReport_fourth (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 0.02) :
    (∫ x, centerReport ε h x^4 ∂shapeLaw ε h) ≤ 4 :=
  (centerReport_bound hh he).four.trans (by norm_num)

end
end V8.RealModel
