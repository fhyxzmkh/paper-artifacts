import V8Math.SignArc

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def lowerCubic (x : ℝ) := 1-x+x^2/2-x^3/6

theorem quadratic_neg_exp {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1-x+x^2/2 := by
  let f := fun z : ℝ => 1-z+z^2/2-Real.exp (-z)
  have hd (z : ℝ) : HasDerivAt f (-1+z+Real.exp (-z)) z := by
    have h := hasDerivAt_id' z
    have h1 := (((h.const_sub 1).add ((h.pow 2).div_const 2)).sub h.neg.exp)
    convert h1 using 1
    norm_num
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)).continuousOn
      (f' := fun z => -1+z+Real.exp (-z)) (fun z _ => (hd z).hasDerivWithinAt)
    intro z _
    linarith [Real.add_one_le_exp (-z)]
  have h := hm (show (0:ℝ) ∈ Ici 0 by simp) hx hx
  norm_num [f] at h
  linarith

theorem cubic_exp_remainder :
    MonotoneOn (fun x => Real.exp (-x)-lowerCubic x) (Ici 0) := by
  have hd (z : ℝ) : HasDerivAt (fun x => Real.exp (-x)-lowerCubic x)
      (1-z+z^2/2-Real.exp (-z)) z := by
    have h := hasDerivAt_id' z
    have h1 := h.neg.exp.sub (((h.const_sub 1).add ((h.pow 2).div_const 2)).sub
      ((h.pow 3).div_const 6))
    convert h1 using 1
    · rfl
    · norm_num
      ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)).continuousOn
    (f' := fun z => 1-z+z^2/2-Real.exp (-z)) (fun z _ => (hd z).hasDerivWithinAt)
  exact fun z hz => sub_nonneg.mpr (quadratic_neg_exp (interior_subset hz))

theorem cubic_lower_exp {x : ℝ} (hx : 0 ≤ x) :
    lowerCubic x ≤ Real.exp (-x) := by
  have h := cubic_exp_remainder (show (0:ℝ) ∈ Ici 0 by simp) hx hx
  simp [lowerCubic] at h ⊢
  linarith

theorem cubic_exp_diff {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    Real.exp (-a)-Real.exp (-b) ≤ lowerCubic a - lowerCubic b := by
  have h := cubic_exp_remainder ha (ha.trans hb) hb
  linarith

end
end V8.RealModel
