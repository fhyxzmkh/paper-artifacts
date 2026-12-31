import V8Math.StarGrowth
import V8Math.PairMinimax
import V8Math.EdgeLocation

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open TailBridge

def targetShift (u : ℝ) := √(u^2-2048)
def targetCoefficient : ℝ := 1/(2^72*exp 1024)

theorem targetCoefficient_pos : 0 < targetCoefficient := by unfold targetCoefficient; positivity

variable {u ε : ℝ}

theorem target_shift_sq (hu : 256 ≤ u) : targetShift u ^ 2 = u^2-2048 :=
  sq_sqrt (by nlinarith)

theorem target_shift_range (hu : 256 ≤ u) :
    128 ≤ targetShift u ∧ targetShift u ≤ u ∧ u ≤ 2*targetShift u ∧
      u^2 ≤ 2*targetShift u^2 := by
  have hs := target_shift_sq hu
  have h0 : 0 ≤ targetShift u := sqrt_nonneg _
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

theorem target_gap (he : ε ∈ Ioc (0:ℝ) (1/2)) (hu : 256 ≤ u) :
    (radius ε/u)^2 < (radius ε)^2/(targetShift u)^2-94*ε^2/(targetShift u)^4 := by
  have hp : 0 < u := by linarith
  obtain ⟨ht,_,_,hv⟩ := target_shift_range hu
  have hb : 0 < targetShift u := by linarith
  have hs := target_shift_sq hu
  have he' := pow_le_pow_left₀ (by linarith [he.1] : 0 ≤ ε/2) (radius_compare he).1 2
  have hh : 94*ε^2*u^2 < 2048*(radius ε)^2*targetShift u^2 := by
    have hh₁ := mul_le_mul_of_nonneg_left hv (sq_nonneg ε)
    have hh₂ := mul_le_mul_of_nonneg_right he' (sq_nonneg (targetShift u))
    have hh₃ := mul_pos (sq_pos_of_pos he.1) (sq_pos_of_pos hb)
    linarith only [hh₁,hh₂,hh₃]
  field_simp
  linarith only [hh,congrArg (fun x => (radius ε)^2*targetShift u^2*x) hs]

theorem shift_leading (he : ε ∈ Ioc (0:ℝ) (1/2)) (hu : 256 ≤ u) :
    starBudget ε u*ε^2*phi (targetShift u)/(targetShift u)^3 ≤ 32*exp 1024 := by
  have hs := target_shift_sq hu
  obtain ⟨ht,_,hr,_⟩ := target_shift_range hu
  have hp : 0 < u := by linarith
  have hb : 0 < targetShift u := by linarith
  have hε : ε^2 ≤ 2*(4*base ε*(radius ε)^2) := by
    have hi := mul_le_mul_of_nonneg_right (base_unit he).1 (sq_nonneg (radius ε))
    linarith only [hi,pow_le_pow_left₀ (by linarith [he.1] : 0 ≤ ε/2) (radius_compare he).1 2]
  have hl : starBudget ε u*ε^2*phi (targetShift u)/(targetShift u)^3 ≤
      2*(starBudget ε u*leading ε (targetShift u))*targetShift u^2 := by
    have hf := phi_pos (targetShift u)
    have hx := star_positive he hp
    unfold leading
    field_simp
    linarith only [hε]
  apply hl.trans
  rw [star_lead he,show (u^2-targetShift u^2)/2-1 = 1023 by linarith only [hs]]
  calc
    _ = 4*(u/targetShift u)^3 * exp 1023 := by field_simp; ring
    _ ≤ 4*(2:ℝ)^3 * exp 1024 := by
      gcongr
      · exact (div_le_iff₀ hb).mpr hr
      · norm_num
    _ = _ := by ring

end
end V8.RealModel
