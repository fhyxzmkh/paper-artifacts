import V8Math.QuadSingle

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def quadSide (w : ℝ) : ℝ := if 0 ≤ w then 1 else -1
def quadC : ℝ := 1-0.012^2
def quadD (s : ℝ) := 2*0.012*(s+0.012)
def quadL (s y : ℝ) := quadC+quadD s * oddGaussianTail y
def quadDensity (s y d : ℝ) := if |d| ≤ y then quadC+quadD s else quadC
def quadWeight (w d : ℝ) := quadFactor ((w+d)/√2)*quadFactor ((w-d)/√2)

theorem quad_side (w : ℝ) : quadSide w = 1 ∨ quadSide w = -1 := by
  unfold quadSide; split <;> simp

theorem quad_mag (w : ℝ) : quadSide w*w = |w| := by
  rw [quadSide]; split
  · rw [one_mul,abs_of_nonneg ‹_›]
  · rw [neg_one_mul,abs_of_neg (not_le.mp ‹_›)]

theorem quad_weight (w : ℝ) :
    quadWeight w =ᵐ[standardG] quadDensity (quadSide w) |w| := by
  filter_upwards [normal_avoid w,normal_avoid (-w)] with d hd hn
  have hr : 0 < √(2:ℝ) := by positivity
  have hp (x : ℝ) (hx : 0 < x) : quadFactor (x/√2) = 1+0.012 :=
    quad_factor_pos (div_pos hx hr)
  have hm (x : ℝ) (hx : x < 0) : quadFactor (x/√2) = 1-0.012 :=
    quad_factor_neg (div_neg_of_neg_of_pos hx hr)
  rw [quadWeight,quadDensity,quadSide]
  by_cases h : |d| ≤ |w|
  · rw [ite_eq_left h]
    replace h := abs_le.mp h
    split
    · rw [abs_of_nonneg ‹0 ≤ w›] at h
      rw [hp _ (by grind),hp _ (by grind)]
      norm_num [quadC,quadD]
    rw [abs_of_neg (not_le.mp ‹¬0 ≤ w›)] at h
    rw [hm _ (by grind),hm _ (by grind)]
    norm_num [quadC,quadD]
  rw [ite_eq_right h]
  rcases lt_or_gt_of_ne hd with h1|h1
  · rw [hm _ (by grind [abs_le]),hp _ (by linarith)]
    norm_num [quadC]
  rw [hp _ (by grind [abs_le]),hm _ (by linarith)]
  norm_num [quadC]

theorem quad_density_int (s y : ℝ) : Integrable (quadDensity s y) standardG := by
  have hm : MeasurableSet {d : ℝ | |d| ≤ y} :=
    measurableSet_le continuous_id'.abs.measurable measurable_const
  exact Integrable.piecewise hm.nullMeasurableSet (integrable_const _) (integrable_const _)

theorem quad_density_even (s y d : ℝ) :
    quadDensity s y (-d) = quadDensity s y d := by simp [quadDensity]

theorem quad_density_mean (s : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    (∫ d, quadDensity s y d ∂standardG) = quadL s y := by
  have hm : MeasurableSet {d : ℝ | |d| < |y|} :=
    measurableSet_lt continuous_id'.abs.measurable measurable_const
  have he : quadDensity s y =ᵐ[standardG] fun d =>
      quadC+{d : ℝ | |d| < |y|}.indicator (fun _ => quadD s) d := by
    filter_upwards [normal_avoid y,normal_avoid (-y)] with d hd hn
    have hl : |d| ≠ y := by rw [← abs_of_nonneg hy,ne_eq,abs_eq_abs]; tauto
    simp [quadDensity,indicator,abs_of_nonneg hy,le_iff_lt_or_eq,hl]
    split <;> simp
  rw [integral_congr_ae he,integral_add (integrable_const _)
    ((integrable_const _).indicator hm),integral_indicator_const _ hm,integral_const,
    probReal_univ,one_smul,smul_eq_mul,hidden_hit,abs_of_nonneg (oddGaussianTail_nonneg hy),
    quadL,mul_comm (quadD s)]

end
end V8.RealModel
