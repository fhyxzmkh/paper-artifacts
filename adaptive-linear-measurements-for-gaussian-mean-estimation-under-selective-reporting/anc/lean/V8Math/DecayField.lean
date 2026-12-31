import V8Math.PathSpatial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def DecayBound (K : ℝ) (f : ℝ → ℝ) := ∀ x, |f x| ≤ K*exp (-|x|)

theorem falling_exp_int : Integrable (fun x : ℝ => exp (-|x|)) := by
  rw [← integrableOn_univ,← (show Iic (0:ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi)]
  apply IntegrableOn.union
  · apply (integrableOn_exp_Iic 0).congr_fun _ measurableSet_Iic
    intro x hx
    simp [abs_of_nonpos (mem_Iic.mp hx)]
  · apply (integrableOn_exp_neg_Ioi 0).congr_fun _ measurableSet_Ioi
    intro x hx
    simp only [abs_of_pos (mem_Ioi.mp hx)]

variable {K : ℝ} {f g : ℝ → ℝ}

theorem DecayBound.nonneg (h : DecayBound K f) : 0 ≤ K := by
  simpa using (abs_nonneg _).trans (h 0)

theorem DecayBound.int (h : DecayBound K f) (mf : Measurable f) : Integrable f :=
  (falling_exp_int.const_mul _).mono' mf.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs];exact h x)

theorem DecayBound.near (h : DecayBound K f) {x y D : ℝ} (hy : |y-x| ≤ D) :
    |f y| ≤ K*exp D*exp (-|x|) := by
  apply (h y).trans
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ h.nonneg
  apply exp_le_exp.mpr
  have hh := abs_sub_abs_le_abs_sub x y
  rw [abs_sub_comm] at hh
  linarith

structure DecayDerivative (f g : ℝ → ℝ) : Prop where
  cont : Continuous f
  meas : Measurable g
  right : ∀ x, HasDerivWithinAt f (g x) (Ici x) x
  full : ∀ᵐ x, HasDerivAt f (g x) x
  decay : ∃ K, DecayBound K g

theorem DecayDerivative.lip_order (h : DecayDerivative f g) (hg : DecayBound K g)
    {x y z D : ℝ} (hy : |y-x| ≤ D) (hz : |z-x| ≤ D) (hzy : z ≤ y) :
    |f y-f z| ≤ K*exp D*exp (-|x|) * |y-z| := by
  have H := norm_image_sub_le_of_norm_deriv_right_le_segment (a := z) (b := y)
    h.cont.continuousOn (fun u _ => h.right u)
    (C := K*exp D*exp (-|x|)) (by
      intro u hu
      rw [Real.norm_eq_abs]
      apply hg.near
      rw [abs_le] at hy hz ⊢
      constructor <;> linarith [hu.1,hu.2]) y (right_mem_Icc.mpr hzy)
  rwa [Real.norm_eq_abs,← abs_of_nonneg (sub_nonneg.mpr hzy)] at H

theorem DecayDerivative.lip (h : DecayDerivative f g) (hg : DecayBound K g)
    {x y z D : ℝ} (hy : |y-x| ≤ D) (hz : |z-x| ≤ D) :
    |f y-f z| ≤ K*exp D*exp (-|x|) * |y-z| := by
  rcases le_total z y with hzy|hzy
  · exact h.lip_order hg hy hz hzy
  rw [abs_sub_comm,abs_sub_comm y]
  exact h.lip_order hg hz hy hzy

end
end V8.RealModel
