import V8Math.ProjectedFixedBandA00
import V8Math.ProjectedFixedBandA04
import V8Math.ProjectedFixedBandA08
import V8Math.ProjectedFixedBandA12
import V8Math.ProjectedFixedBandA16
import V8Math.ProjectedFixedBandA20
import V8Math.ProjectedFixedBandA24
import V8Math.ProjectedFixedBandA28
import V8Math.ProjectedFixedBandB00
import V8Math.ProjectedFixedBandB04
import V8Math.ProjectedFixedBandB08
import V8Math.ProjectedFixedBandB12

set_option autoImplicit false
set_option maxRecDepth 16000

namespace V8.RealModel.QuadCheck

theorem fixedBandPanelAChecks {r : BandTableRow} (hr : r ∈ bandPanelA) :
    FixedBandExpandedCertificate 5 4 r ∧ FixedBandEqualCertificate r := by
  have hs : bandPanelA = ((bandPanelA.drop 0).take 4) ++ ((bandPanelA.drop 4).take 4) ++ ((bandPanelA.drop 8).take 4) ++ ((bandPanelA.drop 12).take 4) ++ ((bandPanelA.drop 16).take 4) ++ ((bandPanelA.drop 20).take 4) ++ ((bandPanelA.drop 24).take 4) ++ ((bandPanelA.drop 28).take 4) := rfl
  rw [hs] at hr
  simp only [List.mem_append,or_assoc] at hr
  rcases hr with h | h | h | h | h | h | h | h
  · exact fixedBandPanelA00Checks h
  · exact fixedBandPanelA04Checks h
  · exact fixedBandPanelA08Checks h
  · exact fixedBandPanelA12Checks h
  · exact fixedBandPanelA16Checks h
  · exact fixedBandPanelA20Checks h
  · exact fixedBandPanelA24Checks h
  · exact fixedBandPanelA28Checks h

theorem fixedBandPanelA_lower {r : BandTableRow} (hr : r ∈ bandPanelA) {N : ℕ}
    (hN : bandExpandedQueries 5 4 r.queries ≤ N) :
    (r.lowerMillionths:ℝ)/1000000 < fixedMinimax N (bandExpandedQueries 5 4 r.queries) (1/2) :=
  (fixedBandPanelAChecks hr).1.lower hN

theorem fixedBandPanelBChecks {r : BandTableRow} (hr : r ∈ bandPanelB) :
    FixedBandExpandedCertificate 10 7 r := by
  have hs : bandPanelB = ((bandPanelB.drop 0).take 4) ++ ((bandPanelB.drop 4).take 4) ++ ((bandPanelB.drop 8).take 4) ++ ((bandPanelB.drop 12).take 1) := rfl
  rw [hs] at hr
  simp only [List.mem_append,or_assoc] at hr
  rcases hr with h | h | h | h
  · exact fixedBandPanelB00Checks h
  · exact fixedBandPanelB04Checks h
  · exact fixedBandPanelB08Checks h
  · exact fixedBandPanelB12Checks h

theorem fixedBandPanelB_lower {r : BandTableRow} (hr : r ∈ bandPanelB) {N : ℕ}
    (hN : bandExpandedQueries 10 7 r.queries ≤ N) :
    (r.lowerMillionths:ℝ)/1000000 < fixedMinimax N (bandExpandedQueries 10 7 r.queries) (1/2) :=
  (fixedBandPanelBChecks hr).lower hN

theorem fixedBandPanelA_equal_lower {r : BandTableRow} (hr : r ∈ bandPanelA) {N : ℕ}
    (hN : r.queries ≤ N) :
    ((r.equalBudgetLowerMillionths.getD 0 : ℕ):ℝ)/1000000 < fixedMinimax N r.queries (1/2) :=
  (fixedBandPanelAChecks hr).2.lower hN

end V8.RealModel.QuadCheck

#print axioms V8.RealModel.QuadCheck.fixedBandPanelA_lower
#print axioms V8.RealModel.QuadCheck.fixedBandPanelB_lower
#print axioms V8.RealModel.QuadCheck.fixedBandPanelA_equal_lower
