import Paper.L2MomentBody

set_option autoImplicit false

namespace Paper

open MeasureTheory Set
open scoped RealInnerProductSpace

variable {α ι : Type*} [MeasurableSpace α]

/-- Normalizing the weighted moment vectors preserves convexity by adjusting
the mixture coefficients by the two normalizing integrals. -/
theorem convex_l2MomentBody (μ : Measure α) [IsProbabilityMeasure μ]
    (R : ℝ) (f : ι → Lp ℝ 2 μ) : Convex ℝ (l2MomentBody μ R f) := by
  rintro _ ⟨w,hw,rfl⟩ _ ⟨z,hz,rfl⟩ a b ha hb hab
  let d := ⟪constL2 μ 1,w⟫
  let e := ⟪constL2 μ 1,z⟫
  let S := a*e+b*d
  have hd : 1 ≤ d := l2_weight_denominator_ge_one μ hw
  have he : 1 ≤ e := l2_weight_denominator_ge_one μ hz
  have hS : 0 < S := by
    change 0 < a*e+b*d
    nlinarith [mul_nonneg ha (sub_nonneg.mpr he),mul_nonneg hb (sub_nonneg.mpr hd)]
  let p := a*e/S
  let q := b*d/S
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hpq : p+q = 1 := by
    change a*e/S+b*d/S = 1
    rw [← add_div]
    exact div_self hS.ne'
  let w' := p • w + q • z
  have hw' : w' ∈ l2WeightBox μ R := convex_l2WeightBox μ R hw hz hp hq hpq
  have hD : ⟪constL2 μ 1,w'⟫ = d*e/S := by
    change ⟪constL2 μ 1,p • w + q • z⟫ = _
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    change p*d+q*e = _
    unfold p q
    field_simp
    exact hab
  have hd₀ := (zero_lt_one.trans_le hd).ne'
  have he₀ := (zero_lt_one.trans_le he).ne'
  refine ⟨w',hw',?_⟩
  funext j
  change ⟪f j,p • w + q • z⟫/⟪constL2 μ 1,w'⟫ =
    a*(⟪f j,w⟫/d)+b*(⟪f j,z⟫/e)
  rw [hD,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  unfold p q
  field_simp

end Paper

