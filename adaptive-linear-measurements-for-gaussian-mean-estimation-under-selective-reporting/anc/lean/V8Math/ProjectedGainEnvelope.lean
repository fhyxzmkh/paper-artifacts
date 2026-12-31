import V8Math.ProjectedGain
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

open Real MeasureTheory Set
open scoped Real Interval
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace V8.RealModel
noncomputable section

/-- The integrand in the normalized binary payoff before the factor of two. -/
def projectedGainDensity (θ ψ w : ℝ) :=
  √(1-w^2) * exp (ψ-θ*artanh w)

/-- An integrable bound that also covers the two extreme posterior actions. -/
def projectedGainEnvelope (w : ℝ) := (√(1-|w|))⁻¹

theorem projected_gain_envelope_nonneg (w : ℝ) : 0 ≤ projectedGainEnvelope w :=
  inv_nonneg.mpr (sqrt_nonneg _)

theorem projected_gain_envelope_integrable :
    IntervalIntegrable projectedGainEnvelope volume (-1) 1 := by
  have hp : IntervalIntegrable (fun x : ℝ => x ^ ((-1:ℝ)/2)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h₁ : IntervalIntegrable (fun x : ℝ => (1+x) ^ ((-1:ℝ)/2)) volume (-1) 0 := by
    simpa only [zero_sub, sub_self] using hp.comp_add_left 1
  have h₂ : IntervalIntegrable (fun x : ℝ => (1-x) ^ ((-1:ℝ)/2)) volume 0 1 := by
    simpa only [sub_zero, sub_self] using (hp.comp_sub_left 1).symm
  have hL : IntervalIntegrable projectedGainEnvelope volume (-1) 0 := by
    refine h₁.congr_uIoo ?_
    intro x hx
    rw [uIoo_of_le (by norm_num : (-1:ℝ) ≤ 0)] at hx
    change (1+x) ^ ((-1:ℝ)/2) = projectedGainEnvelope x
    rw [projectedGainEnvelope, abs_of_nonpos hx.2.le, sub_neg_eq_add, sqrt_eq_rpow,
      show (-1:ℝ)/2 = -(1/2) by ring, rpow_neg (by linarith only [hx.1] : 0 ≤ 1+x)]
  have hR : IntervalIntegrable projectedGainEnvelope volume 0 1 := by
    refine h₂.congr_uIoo ?_
    intro x hx
    rw [uIoo_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    change (1-x) ^ ((-1:ℝ)/2) = projectedGainEnvelope x
    rw [projectedGainEnvelope, abs_of_nonneg hx.1.le, sqrt_eq_rpow,
      show (-1:ℝ)/2 = -(1/2) by ring, rpow_neg (sub_nonneg.mpr hx.2.le)]
  exact hL.trans hR

private theorem sqrt_exp_abs_artanh {w : ℝ} (hw : w ∈ Ioo (-1:ℝ) 1) :
    √(1-w^2) * exp (|artanh w|) = 1+|w| := by
  have hs : 0 < √(1-w^2) := sqrt_pos_of_pos
    (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one w).mpr (abs_lt.mpr hw)))
  have hforall (u : ℝ) : exp (|u|) = cosh u+|sinh u| := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (sinh_nonneg_iff.mpr h), cosh_add_sinh]
    · rw [abs_of_nonpos h, abs_of_nonpos (sinh_nonpos_iff.mpr h)]
      simpa only [sub_eq_add_neg] using (cosh_sub_sinh u).symm
  rw [hforall, cosh_artanh hw, sinh_artanh hw, abs_div, abs_of_pos hs]
  field_simp [hs.ne']

private theorem exp_abs_artanh_le_envelope {w : ℝ} (hw : w ∈ Ioo (-1:ℝ) 1) :
    exp (|artanh w|) ≤ 2*projectedGainEnvelope w := by
  have ah := abs_lt.mpr hw
  have hs : 0 < √(1-|w|) := sqrt_pos_of_pos (sub_pos.mpr ah)
  have hc : √(1-|w|) ≤ √(1-w^2) := by
    apply sqrt_le_sqrt
    nlinarith only [mul_nonneg (abs_nonneg w) (sub_nonneg.mpr ah.le), sq_abs w]
  unfold projectedGainEnvelope
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ hs).mpr
  calc
    _ ≤ exp (|artanh w|) * √(1-w^2) := mul_le_mul_of_nonneg_left hc (exp_pos _).le
    _ = 1+|w| := by rw [mul_comm, sqrt_exp_abs_artanh hw]
    _ ≤ 2 := by linarith only [ah.le]

/-- The same integrable envelope bounds the gain integrand and its parameter derivative. -/
theorem projected_gain_density_envelope {θ ψ y w : ℝ} (hθ : |θ| ≤ 3/2)
    (hw : w ∈ Icc (-1:ℝ) 1) :
    (1+|y-artanh w|) * projectedGainDensity θ ψ w ≤
      8*(1+|y|) * exp (|ψ|) * projectedGainEnvelope w := by
  by_cases hwi : w ∈ Ioo (-1:ℝ) 1
  · let z := artanh w
    have hneg : -θ*z ≤ (3/2) * |z| := calc
      _ = -(θ*z) := neg_mul _ _
      _ ≤ |θ*z| := neg_le_abs _
      _ = |θ| * |z| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hθ (abs_nonneg z)
    have hψ : ψ-θ*z ≤ |ψ|+(3/2) * |z| := by linarith only [hneg, le_abs_self ψ]
    have hz : 1+|z| ≤ 2*exp (|z|/2) := by
      linarith only [add_one_le_exp (|z|/2)]
    have hyz : 1+|y-z| ≤ 2*(1+|y|) * exp (|z|/2) := calc
      _ ≤ 1+(|y|+|z|) := add_le_add_right (abs_sub y z) 1
      _ ≤ (1+|y|) * (1+|z|) := by nlinarith only [mul_nonneg (abs_nonneg y) (abs_nonneg z)]
      _ ≤ (1+|y|) * (2*exp (|z|/2)) := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = _ := by ring
    have hroot : √(1-w^2) * exp (|z|) ≤ 2 := by
      change √(1-w^2) * exp (|artanh w|) ≤ 2
      rw [sqrt_exp_abs_artanh hwi]
      linarith only [(abs_lt.mpr hwi).le]
    have he : exp (|z|/2) * exp ((3/2) * |z|) = exp (|z|) * exp (|z|) := by
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    unfold projectedGainDensity
    change (1+|y-z|) * (√(1-w^2) * exp (ψ-θ*z)) ≤ _
    calc
      _ ≤ (2*(1+|y|) * exp (|z|/2)) * (√(1-w^2) * (exp (|ψ|) * exp ((3/2) * |z|))) := by
        rw [← exp_add]
        exact mul_le_mul hyz (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hψ) (sqrt_nonneg _))
          (by positivity) (by positivity)
      _ = 2*(1+|y|) * exp (|ψ|) * (√(1-w^2) * (exp (|z|/2) * exp ((3/2) * |z|))) := by ring
      _ = 2*(1+|y|) * exp (|ψ|) * ((√(1-w^2) * exp (|z|)) * exp (|z|)) := by rw [he]; ring
      _ ≤ 2*(1+|y|) * exp (|ψ|) * (2*(2*projectedGainEnvelope w)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hroot (exp_abs_artanh_le_envelope hwi)
          (exp_pos _).le (by norm_num)) (by positivity)
      _ = _ := by ring
  · rcases eq_or_lt_of_le hw.1 with h | h
    · rw [← h]
      norm_num [projectedGainDensity, projectedGainEnvelope]
    rcases eq_or_lt_of_le hw.2 with h' | h'
    · rw [h']
      norm_num [projectedGainDensity, projectedGainEnvelope]
    exact False.elim (hwi ⟨h,h'⟩)

end
end V8.RealModel
