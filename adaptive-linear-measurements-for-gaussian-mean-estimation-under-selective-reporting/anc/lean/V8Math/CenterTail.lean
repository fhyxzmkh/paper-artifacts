import V8Math.CenterTransfer
import V8Math.TailParts

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def centerEnvelope (u τ z : ℝ) := (1+|u|+|τ*z|)^2
def centerTail (u τ : ℝ) := {z : ℝ | 1-|u| < |τ*z|}.indicator (centerEnvelope u τ)
def centerTailCost (u τ : ℝ) := ∫ z, centerTail u τ z ∂standardG

theorem centerEnvelope_int (u τ : ℝ) : Integrable (centerEnvelope u τ) standardG := by
  have hi : MemLp (fun z => |τ*z|) 2 standardG := (standardG_memLp.const_mul τ).abs
  exact ((memLp_const (1+|u|)).add hi).integrable_sq

theorem centerTail_int (u τ : ℝ) : Integrable (centerTail u τ) standardG :=
  (centerEnvelope_int _ _).indicator (measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_id'.const_mul _)))

theorem centerTail_nonneg (u τ z : ℝ) : 0 ≤ centerTail u τ z := by
  rw [centerTail,indicator]
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem centerTailCost_neg (u τ : ℝ) : centerTailCost (-u) τ = centerTailCost u τ := by
  have he : centerEnvelope (-u) τ = centerEnvelope u τ := by ext z;simp [centerEnvelope]
  simp only [centerTailCost,centerTail,he,abs_neg]

theorem centerEnvelope_bound {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (u τ z : ℝ) :
    (x-(u+τ*z))^2 ≤ centerEnvelope u τ z := by
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (by positivity : 0 ≤ 1+|u|+|τ*z|)]
  exact (abs_sub _ _).trans (by linarith only [abs_le.mpr hx,abs_add_le u (τ*z)])

def halfSquare (x : ℝ) := (Ioi x).indicator (fun z => z^2)

theorem halfSquare_int (x : ℝ) : Integrable (halfSquare x) standardG :=
  standardG_memLp.integrable_sq.indicator measurableSet_Ioi

theorem halfSquare_meas (x : ℝ) : Measurable (halfSquare x) :=
  (measurable_id'.pow_const _).indicator measurableSet_Ioi

theorem halfSquare_mean (x : ℝ) :
    (∫ z, halfSquare x z ∂standardG) = Q x+x*phi x := by
  rw [halfSquare,integral_indicator measurableSet_Ioi,standard_upper_second]

theorem halfSquare_nonneg (x z : ℝ) : 0 ≤ halfSquare x z := by
  rw [halfSquare,indicator]
  split <;> positivity

theorem centerTail_majorant {u τ : ℝ} (hu : |u| ≤ 0.01) (ht : 0 < τ) (z : ℝ) :
    centerTail u τ z ≤ 9*τ^2*(halfSquare (0.99/τ) z+halfSquare (0.99/τ) (-z)) := by
  have hi := halfSquare_nonneg (0.99/τ) z
  have hj := halfSquare_nonneg (0.99/τ) (-z)
  rw [centerTail,indicator]
  split
  · rename_i hz
    change 1-|u| < |τ*z| at hz
    have h : 0.99/τ < |z| := by rw [div_lt_iff₀ ht];rw [abs_mul,abs_of_pos ht] at hz;linarith
    have he : z^2 ≤ halfSquare (0.99/τ) z+halfSquare (0.99/τ) (-z) := by
      rcases lt_abs.mp h with h|h
      · rw [halfSquare,indicator_of_mem (mem_Ioi.mpr h)]
        exact le_add_of_nonneg_right hj
      · have hh : halfSquare (0.99/τ) (-z) = z^2 := by
          rw [halfSquare,indicator_of_mem (mem_Ioi.mpr (by linarith)),neg_sq]
        rw [hh]
        exact le_add_of_nonneg_left hi
    unfold centerEnvelope
    refine (pow_le_pow_left₀ (by positivity)
      (show 1+|u|+|τ*z| ≤ 3*|τ*z| by linarith) 2).trans ?_
    rw [mul_pow,sq_abs,mul_pow,← mul_assoc]
    rw [show (3:ℝ)^2=9 by norm_num]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  · positivity

end
end V8.RealModel
