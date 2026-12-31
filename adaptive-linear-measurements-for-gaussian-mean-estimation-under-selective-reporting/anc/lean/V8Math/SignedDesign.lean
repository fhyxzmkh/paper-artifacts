import V8Math.SignedProtocol

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

/-- The fixed design recovers this contrast from the two pair sums. -/
def signedFixedContrast4 : Fin 4 → ℝ := ![1/2,1/2,-1/2,-1/2]

/-- Unit raw total of the four reports in the fixed design. -/
def signedTotal4 : Fin 4 → ℝ := fun _ => 1/2

theorem signed_fixed_row_data :
    rowRead signedFixedContrast4 signedFixedContrast4 = 1 ∧
    rowRead signedTotal4 signedTotal4 = 1 ∧
    rowRead signedFixedContrast4 signedTotal4 = 0 ∧
    (∑ i, signedFixedContrast4 i) = 0 ∧
    (∑ i, signedTotal4 i) = √(4:ℝ) ∧
    (∑ i, |signedFixedContrast4 i|) = 2 ∧ (∑ i, |signedTotal4 i|) = 2 := by
  have h4 : √(4:ℝ) = 2 := by rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num [signedFixedContrast4,signedTotal4,rowRead,Fin.sum_univ_succ,h4]

theorem signed_fixed_active (i : Fin 4) : signedFixedContrast4 i^2 = 0.25 := by
  fin_cases i <;> norm_num [signedFixedContrast4]

theorem signed_adaptive_row_data :
    rowRead signedContrast4 signedContrast4 = 1 ∧
    rowRead signedTotal2 signedTotal2 = 1 ∧
    rowRead signedContrast4 signedTotal2 = 0 := by
  exact ⟨by simpa only [rowRead,sq] using signedContrast4_unit,
    by simpa only [rowRead,sq] using signedTotal2_unit,signedContrast4_perp⟩

theorem signed_adaptive_active (i : Fin 4) :
    signedTotal2 i = 0 ∨ signedContrast4 i^2 = 0.497 := by
  fin_cases i <;> simp [signedTotal2,signedContrast4,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.497)]

theorem signed_adaptive_active_card : (Finset.univ.filter (fun i => signedTotal2 i ≠ 0)).card ≤ 2 := by
  classical
  have h : Finset.univ.filter (fun i => signedTotal2 i ≠ 0) = ({0,1} : Finset (Fin 4)) := by
    ext i
    fin_cases i <;> simp [signedTotal2]
  rw [h]
  decide

theorem signed_fixed_active_card : (Finset.univ.filter (fun i => signedTotal4 i ≠ 0)).card ≤ 4 := by
  simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin 4))) (fun i => signedTotal4 i ≠ 0)

end
end V8.RealModel
