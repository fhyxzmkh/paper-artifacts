import V8Math.PlanPadding

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N k m : ℕ}

theorem mill_many (hN : 1000000 ≤ N) (h₁ : 50 ≤ k) (h₂ : k ≤ 100) :
    millCeiling N k + 0.000019 < fixedMinimax N (2*k+2) 0.012/millUnit^2 := by
  have hr : MillRange 1000000 (2*k+2) (millWidth k) := mill_range le_rfl (by omega) h₂
  apply lt_trans _ (mill_lower (mill_range hN (by omega) h₂))
  linarith only [mill_gap_mono h₂ hr hN,mill_gap_large h₁ h₂]

theorem mill_few (hN : 5000000 ≤ N) (h₁ : 1 ≤ k) (h₂ : k ≤ 100) :
    millCeiling N k + 0.00000045 < fixedMinimax N (2*k+1) 0.012/millUnit^2 := by
  have hr : MillRange 5000000 (2*k+1) (millWidth k) := mill_range (by norm_num) (by omega) h₂
  apply lt_trans _ (mill_lower (mill_range (by omega) (by omega) h₂))
  linarith only [mill_gap_mono h₂ hr hN,mill_gap_small h₁ h₂]

theorem mill_fixed_range (hN : 1000000 ≤ N) (h₁ : 101 ≤ m) (h₂ : m ≤ 201) :
    millCeiling N ((m-1)/2) + 0.000019 < fixedMinimax N m 0.012/millUnit^2 := by
  let k := (m-1)/2
  have hh := mill_many hN (show 50 ≤ k by unfold k;omega) (by unfold k;omega)
  rcases (show m = 2*k+1 ∨ m = 2*k+2 by unfold k;omega) with hm|hm
  · exact hh.trans_le (div_le_div_of_nonneg_right
      ((fixed_more N (2*k+1) 0.012).trans_eq (congrArg (fun n => fixedMinimax N n 0.012) hm.symm))
      (sq_nonneg _))
  exact hh.trans_eq (congrArg (fun n => fixedMinimax N n 0.012/millUnit^2) hm.symm)

theorem mill_fixed_odd (hN : 5000000 ≤ N) (h₁ : 3 ≤ m) (h₂ : m ≤ 201) (hm : Odd m) :
    millCeiling N ((m-1)/2) + 0.00000045 < fixedMinimax N m 0.012/millUnit^2 := by
  obtain ⟨k,rfl⟩ := hm
  rw [show (2*k+1-1)/2 = k by omega]
  exact mill_few hN (by omega) (by omega)

end
end V8.RealModel
