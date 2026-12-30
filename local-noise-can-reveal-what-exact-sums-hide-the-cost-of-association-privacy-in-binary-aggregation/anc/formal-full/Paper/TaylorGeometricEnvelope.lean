import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

namespace Paper

open scoped BigOperators

/-- The degree-forty upper envelope used by the frozen exact-hiding
calculator. Each omitted term is bounded by the geometric ratio x/41. -/
theorem exp_le_forty_term_geometric_envelope {x : ℝ} (hx : 0 ≤ x) (hx' : x < 41) :
    Real.exp x ≤ (∑ j ∈ Finset.range 41, x^j/(j.factorial : ℝ))+
      (x^40/(Nat.factorial 40 : ℝ))*(x/(41-x)) := by
  let f (j : ℕ) := x^j/(j.factorial : ℝ)
  let ρ : ℝ := x/41
  have hρ₀ : 0 ≤ ρ := by unfold ρ; positivity
  have hρ : ρ < 1 := by
    unfold ρ
    exact (div_lt_iff₀ (by norm_num)).mpr (by simpa using hx')
  have hf₀ (j : ℕ) : 0 ≤ f j := by unfold f; positivity
  have hStep (j : ℕ) : f (j+1) = f j*(x/((j+1 : ℕ) : ℝ)) := by
    have hj : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hj' : (0 : ℝ) < (((j+1 : ℕ) : ℝ)) := by exact_mod_cast (Nat.succ_pos j)
    simp only [f,Nat.factorial_succ,Nat.cast_mul,pow_succ]
    field_simp [hj.ne',hj'.ne']
  have hStart : f 41 = f 40*ρ := hStep 40
  have hPoint (j : ℕ) : f (41+j) ≤ (f 40*ρ)*ρ^j := by
    induction j with
    | zero => simp only [Nat.add_zero,pow_zero,mul_one,hStart,le_refl]
    | succ j ih =>
      have hD : (41 : ℝ) ≤ ((41+j+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 41 ≤ 41+j+1)
      have hRatio : x/((41+j+1 : ℕ) : ℝ) ≤ ρ :=
        div_le_div_of_nonneg_left hx (by norm_num) hD
      rw [Nat.add_succ,hStep,pow_succ]
      calc
        _ ≤ (f 40*ρ*ρ^j)*ρ := mul_le_mul ih hRatio (by positivity)
          (mul_nonneg (mul_nonneg (hf₀ 40) hρ₀) (pow_nonneg hρ₀ _))
        _ = _ := mul_assoc _ _ _
  have hExp : HasSum f (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [f,div_eq_mul_inv,smul_eq_mul,mul_comm] using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x)
  have hTail : Summable fun j : ℕ => f (41+j) := by
    simpa only [add_comm 41] using (summable_nat_add_iff 41).mpr hExp.summable
  have hGeom : Summable fun j : ℕ => (f 40*ρ)*ρ^j :=
    (summable_geometric_of_lt_one hρ₀ hρ).mul_left _
  have hGeoEq : ρ*(1-ρ)⁻¹ = x/(41-x) := by
    have hden : 41-x ≠ 0 := (sub_pos.mpr hx').ne'
    have hρden : 1-ρ ≠ 0 := (sub_pos.mpr hρ).ne'
    unfold ρ at hρden ⊢
    field_simp [hden,hρden]
  have hSum : (∑ j ∈ Finset.range 41, f j)+(∑' j : ℕ, f (41+j)) = Real.exp x := by
    simpa only [add_comm 41,hExp.tsum_eq] using hExp.summable.sum_add_tsum_nat_add 41
  calc
    _ = _ := hSum.symm
    _ ≤ (∑ j ∈ Finset.range 41, f j)+(∑' j : ℕ, (f 40*ρ)*ρ^j) :=
      add_le_add_right (hTail.tsum_le_tsum hPoint hGeom) _
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ₀ hρ,mul_assoc,hGeoEq]

end Paper

