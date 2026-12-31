import V8Math.GaussianPolynomial

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def machinCut (n : ℕ) (d : ℝ) := ∑ j ∈ Finset.range n,
  (-1:ℝ)^j / ((2*(j:ℝ)+1)*d^(2*j+1))

/-- The actual two rational endpoints used in the manuscript. -/
theorem machin_interval :
    16*machinCut 10 5 - 4*machinCut 11 239 < π ∧
    π < 16*machinCut 11 5 - 4*machinCut 10 239 := by
  constructor
  · refine lt_trans ?_ Real.pi_gt_d20
    norm_num [machinCut,Finset.sum_range_succ]
  · refine lt_trans Real.pi_lt_d20 ?_
    norm_num [machinCut,Finset.sum_range_succ]

def logResidual (y : ℝ) :=
  1/2 * Real.log ((1+y)/(1-y)) -
    ∑ j ∈ Finset.range 16, y^(2*j+1)/(2*(j:ℝ)+1)

theorem log_residual {y : ℝ} (hy : |y| ≤ 1/3) :
    |logResidual y| ≤ |y|^33/(33*(1-y^2)) := by
  let F (t : ℝ) := t^33/(33*(1-y^2))
  let S := Icc (-|y|) |y|
  have hpos : 0 < 1-y^2 := by nlinarith [sq_abs y,abs_nonneg y]
  have h₁ (t : ℝ) (ht : t ∈ S) :
      HasDerivAt logResidual ((t^2)^16/(1-t^2)) t :=
    Real.hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range 16
      (by linarith [ht.1]) (by linarith [ht.2])
  have h₂ (t : ℝ) : HasDerivAt F ((t^2)^16/(1-y^2)) t := by
    unfold F
    convert ((hasDerivAt_id' t).pow 33).div_const (33*(1-y^2)) using 1
    norm_num
    field_simp
  have hc : Convex ℝ (Icc (-|y|) |y|) := convex_Icc (-|y|) |y|
  have hle (t : ℝ) (ht : t ∈ S) : 0 < 1-t^2 ∧ 1-y^2 ≤ 1-t^2 := by
    have hh : t^2 ≤ y^2 := sq_le_sq.mpr (abs_le.mpr ht)
    constructor <;> linarith
  have hm : MonotoneOn logResidual S := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg hc
      (fun t ht => (h₁ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h₁ t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    exact div_nonneg (by positivity) (hle t (interior_subset ht)).1.le
  have hn : MonotoneOn (fun t => F t - logResidual t) S := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg hc
      (fun t ht => ((h₂ t).sub (h₁ t ht)).continuousAt.continuousWithinAt)
      (fun t ht => ((h₂ t).sub (h₁ t (interior_subset ht))).hasDerivWithinAt)
    intro t ht
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) hpos
      (hle t (interior_subset ht)).2)
  have hz : (0:ℝ) ∈ S := ⟨neg_nonpos.mpr (abs_nonneg y),abs_nonneg y⟩
  have hx : y ∈ S := abs_le.mp le_rfl
  have h₀ : logResidual 0 = 0 := by simp [logResidual]
  have hf : F 0 = 0 := by simp [F]
  rcases le_total 0 y with hp|hp
  · have h := hm hz hx hp
    rw [abs_of_nonneg (show 0 ≤ logResidual y by linarith),abs_of_nonneg hp]
    change logResidual y ≤ F y
    linarith [hn hz hx hp]
  · have h := hm hx hz hp
    rw [abs_of_nonpos (show logResidual y ≤ 0 by linarith),abs_of_nonpos hp,neg_pow,
      show (-1:ℝ)^33 = -1 by norm_num,neg_one_mul,neg_div]
    change -logResidual y ≤ -F y
    linarith [hn hx hz hp]

theorem log_series {x y : ℝ} (hx : 0 < x) (he : y = (x-1)/(x+1)) (hy : |y| ≤ 1/3) :
    |Real.log x - 2*(∑ j ∈ Finset.range 16, y^(2*j+1)/(2*(j:ℝ)+1))| ≤
      2*|y|^33/(33*(1-y^2)) := by
  have h := log_residual hy
  have hp : 1-y ≠ 0 := by linarith [le_abs_self y]
  have hh : (1+y)/(1-y) = x := by
    rw [div_eq_iff hp,he]
    field_simp
    ring
  unfold logResidual at h
  rw [hh] at h
  rw [show Real.log x - 2*(∑ j ∈ Finset.range 16, y^(2*j+1)/(2*(j:ℝ)+1)) = 2*(1/2*Real.log x -
      ∑ j ∈ Finset.range 16, y^(2*j+1)/(2*(j:ℝ)+1)) by ring,abs_mul,abs_of_pos
      (show (0:ℝ) < 2 by norm_num),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end
end V8.RealModel
