import V8Math.TargetShift

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

set_option maxRecDepth 6000
variable {u ε : ℝ} {N m l : ℕ}

theorem shift_cost (he : ε ∈ Ioc (0:ℝ) (1/2)) (hu : 256 ≤ u)
    (hm : (m:ℝ) ≤ targetCoefficient*starBudget ε u/roundWeight l u) :
    let p : Edge := ⟨ε,targetShift u,he,(target_shift_range hu).1⟩
    p.η N m l ≤ 1/p.B^2 := by
  obtain ⟨ht,hs,_,_⟩ := target_shift_range hu
  have hp : 0 < targetShift u := by linarith
  have hf := phi_pos (targetShift u)
  have hw := zero_lt_one.trans_le (roundWeight_one l (show 1 ≤ u by linarith))
  have hm' := (le_div_iff₀ hw).mp hm
  have heff : effective N m l (targetShift u) ≤ targetCoefficient*starBudget ε u :=
    (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left
      (roundWeight_mono l (by linarith : 1 ≤ targetShift u) hs) (Nat.cast_nonneg _)).trans hm')
  have hc := mul_le_mul_of_nonneg_left (shift_leading he hu)
    (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^67) targetCoefficient_pos.le)
  rw [show 2^67*targetCoefficient*(32*exp 1024) = 1 by
    unfold targetCoefficient
    field_simp
    norm_num] at hc
  simp only [Edge.η]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left heff (by positivity : 0 ≤ (2:ℝ)^67)) (sq_nonneg _)) hf.le)
    (pow_pos hp 5).le).trans
  field_simp at hc ⊢
  linarith only [hc]

theorem target_necessary {r : ℕ} (he : ε ∈ Ioc (0:ℝ) (1/2)) (hu : 256 ≤ u)
    (hr : 1 ≤ r) (hrisk : batchMinimax N m r ε ≤ (radius ε/u)^2) :
    targetCoefficient*starBudget ε u/roundWeight (r-1) u < m := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  by_contra! hm
  let p : Edge := ⟨ε,targetShift u,he,(target_shift_range hu).1⟩
  have hη : p.η N m l ≤ 1/p.B^2 := shift_cost he hu hm
  have hl := (p.lower_adjustment (p.η_nn N m l) hη).trans ((p.minimax_lower N m l).trans hrisk)
  have h := target_gap he hu
  rw [show (76:ℝ)+18*1 = 94 by norm_num] at hl
  exact h.not_ge hl

end
end V8.RealModel
