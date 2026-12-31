import V8Math.OrderLp

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 190000

namespace V8.RealModel
noncomputable section
namespace Search

/-- Remainder after subtracting the affine part of the upper cap at center. -/
def capRemainder (k center x : ℝ) : ℝ :=
  min x k-min center k-(if center ≤ k then x-center else 0)

private theorem abs_le_fourth_over_cube {x gap : ℝ} (hgap : 0 < gap) (hle : gap ≤ |x|) :
    |x| ≤ x^4/gap^3 := by
  rw [le_div_iff₀ (pow_pos hgap 3)]
  calc
    _ ≤ |x| *|x|^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgap.le hle _) (abs_nonneg _)
    _ = |x|^4 := by ring
    _ = (|x|^2)^2 := by ring
    _ = (x^2)^2 := by rw [sq_abs]
    _ = x^4 := by ring

theorem capRemainder_abs_le_fourth {k center x : ℝ} (hn : center ≠ k) :
    |capRemainder k center x| ≤ (x-center)^4/|center-k|^3 := by
  have hp : 0 < |center-k| := abs_pos.mpr (sub_ne_zero.mpr hn)
  rcases le_or_gt center k with h|h
  · rcases le_or_gt x k with hx|hx
    · simp only [capRemainder,min_eq_left hx,min_eq_left h,ite_eq_left h,sub_self,abs_zero]
      positivity
    · rw [capRemainder,min_eq_right hx.le,min_eq_left h,ite_eq_left h,
        show k-center-(x-center)=k-x by ring,abs_of_nonpos (sub_nonpos.mpr hx.le)]
      have hh : |center-k| ≤ |x-center| := by
        rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr (h.trans hx.le))]
        linarith
      apply le_trans _ (abs_le_fourth_over_cube hp hh)
      rw [abs_of_nonneg (sub_nonneg.mpr (h.trans hx.le))]
      linarith
  · rcases le_or_gt k x with hx|hx
    · simp only [capRemainder,min_eq_right hx,min_eq_right h.le,ite_eq_right h.not_ge,
        sub_self,abs_zero]
      positivity
    · rw [capRemainder,min_eq_left hx.le,min_eq_right h.le,ite_eq_right h.not_ge,sub_zero,
        abs_of_nonpos (sub_nonpos.mpr hx.le)]
      have hh : |center-k| ≤ |x-center| := by
        rw [abs_of_nonneg (sub_nonneg.mpr h.le),abs_of_nonpos (sub_nonpos.mpr (hx.le.trans h.le))]
        linarith
      apply le_trans _ (abs_le_fourth_over_cube hp hh)
      rw [abs_of_nonpos (sub_nonpos.mpr (hx.le.trans h.le))]
      linarith

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem cap_integrable {X : Ω → ℝ} (hX : Integrable X μ) (k : ℝ) :
    Integrable (fun z => min (X z) k) μ := hX.inf (integrable_const _)

private theorem capRemainder_integral {X : Ω → ℝ} (hX : Integrable X μ) (k center : ℝ) :
    Integrable (fun z => capRemainder k center (X z)) μ ∧
      (∫ z, capRemainder k center (X z) ∂μ) =
        (∫ z, min (X z) k ∂μ)-min center k-(if center ≤ k then (∫ z, X z ∂μ)-center else 0) := by
  have hm := cap_integrable hX k
  by_cases h : center ≤ k
  · have ha : Integrable (fun z => X z-center) μ := hX.sub (integrable_const _)
    simp only [capRemainder,ite_eq_left h]
    have hb : Integrable (fun z => min (X z) k-min center k) μ := hm.sub (integrable_const _)
    refine ⟨hb.sub ha,?_⟩
    rw [integral_sub hb ha,integral_sub hm (integrable_const _),
      integral_sub hX (integrable_const _),integral_const,integral_const,probReal_univ,one_smul,one_smul]
  · simp only [capRemainder,ite_eq_right h,sub_zero]
    refine ⟨hm.sub (integrable_const _),?_⟩
    rw [integral_sub hm (integrable_const _),integral_const,probReal_univ,one_smul]

/-- Away from the cap, equal means eliminate the affine terms exactly. -/
theorem cap_mean_difference_fourth {X Y : Ω → ℝ} {k center : ℝ} (hn : center ≠ k)
    (hX : Integrable X μ) (hY : Integrable Y μ)
    (hX₄ : Integrable (fun z => (X z-center)^4) μ) (hY₄ : Integrable (fun z => (Y z-center)^4) μ)
    (hm : (∫ z, X z ∂μ) = ∫ z, Y z ∂μ) :
    |(∫ z, min (X z) k ∂μ)-(∫ z, min (Y z) k ∂μ)| ≤
      ((∫ z, (X z-center)^4 ∂μ)+(∫ z, (Y z-center)^4 ∂μ))/|center-k|^3 := by
  have hRX := capRemainder_integral hX k center
  have hRY := capRemainder_integral hY k center
  have he : (∫ z, min (X z) k ∂μ)-(∫ z, min (Y z) k ∂μ) =
      (∫ z, capRemainder k center (X z) ∂μ)-(∫ z, capRemainder k center (Y z) ∂μ) := by
    rw [hRX.2,hRY.2,hm]
    ring
  have hb (Z : Ω → ℝ) (hZ : Integrable (fun z => capRemainder k center (Z z)) μ)
      (hZ₄ : Integrable (fun z => (Z z-center)^4) μ) :
      |∫ z, capRemainder k center (Z z) ∂μ| ≤ (∫ z, (Z z-center)^4 ∂μ)/|center-k|^3 := by
    apply abs_integral_le_integral_abs.trans
    rw [← integral_div]
    exact integral_mono hZ.abs (hZ₄.div_const _) (fun _ => capRemainder_abs_le_fourth hn)
  rw [he,add_div]
  have ht := abs_sub_le (∫ z, capRemainder k center (X z) ∂μ) 0 (∫ z, capRemainder k center (Y z) ∂μ)
  rw [sub_zero,zero_sub,abs_neg] at ht
  exact ht.trans (add_le_add (hb X hRX.1 hX₄) (hb Y hRY.1 hY₄))

end Search
end
end V8.RealModel

