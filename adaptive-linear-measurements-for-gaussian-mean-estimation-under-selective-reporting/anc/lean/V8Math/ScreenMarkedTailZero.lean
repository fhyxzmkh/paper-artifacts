import V8Math.ScreenMarkedProfiles

open MeasureTheory Set Real
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace V8.RealModel.ScreenGrid
noncomputable section

theorem marked_tailZero_of_lastCell {P : Measure ℝ} (hP : InBand 0 (1/2) P)
    {n r cap c : ℕ} (hn : 0 < n) (hr : 0 < r) (hcap : cap ≤ r)
    {tail : ℤ → QuadCheck.Box} {nodes : ℕ → ℕ} {row : CellEndpoint}
    (hTail : ∀ x, (tail x).Holds (Q (micros x))) (hNodes : ∀ i ≤ 1000, nodes i = gainNode r cap i)
    (hlo : row.lower < 8000000)
    (hLast : row.CertifiedBy tail nodes n r cap c (rowsPerGrid-1)) :
    gridMaximum n ≤ (markMarginal P (r-1) ((cap:ℝ)/r) (micros c) 8).real (Ioi 0) := by
  let ν := markMarginal P (r-1) ((cap:ℝ)/r) (micros c) 8
  have _ := hP.1
  let _ : IsProbabilityMeasure ν := markMarginal_probability P (r-1) ((cap:ℝ)/r) (micros c) 8
  have hy : 0 ≤ micros (row.lower:ℕ) := by unfold micros; positivity
  have hy' : micros (row.lower:ℕ) < 8 := by
    apply (div_lt_iff₀ (by norm_num)).2
    exact_mod_cast hlo
  have hC : (0:ℤ) ≤ c := Int.natCast_nonneg _
  have hAt := marked_maximum_grid_lower hP hr hcap (c:=(c:ℤ)) (y:=(row.lower:ℤ)) hC (by exact_mod_cast hLast.2.2.2.1)
  have hM := CellEndpoint.certifiedBy_lower hTail hr hn hNodes hLast
  have hIndex : rowsPerGrid-1+1=rowsPerGrid := by decide
  rw [hIndex] at hM
  rw [← gridArgument_last hn]
  change gridArgument n rowsPerGrid ≤ ν.real (Ioi 0)
  have hMon : ν.real (Ioi (micros (row.lower:ℕ))) ≤ ν.real (Ioi 0) :=
    measureReal_mono (Ioi_subset_Ioi hy) (measure_ne_top _ _)
  apply le_trans _ hMon
  rw [show ν = _ from rfl,markMarginal_tail P (r-1) _ _ hy hy']
  exact hM.trans hAt

end
end V8.RealModel.ScreenGrid