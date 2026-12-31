import V8Math.BandRowA100000
import V8Math.BandRowA268900
import V8Math.BandRow606900
import V8Math.BandRowsA537900B585100
import V8Math.ScreenA482200Certificate
import V8Math.ScreenA433200Certificate
import V8Math.ScreenA387000Certificate
import V8Math.ScreenA353500Certificate
import V8Math.ScreenA322300Certificate
import V8Math.ScreenA294200Certificate
import V8Math.ScreenA247400Certificate
import V8Math.ScreenA230300Certificate
import V8Math.ScreenA213700Certificate
import V8Math.ScreenA198400Certificate
import V8Math.ScreenA185700Certificate
import V8Math.ScreenA175400Certificate
import V8Math.ScreenA165100Certificate
import V8Math.ScreenA156000Certificate
import V8Math.ScreenA148300Certificate
import V8Math.ScreenA142000Certificate
import V8Math.ScreenA135500Certificate
import V8Math.ScreenA130300Certificate
import V8Math.ScreenA125000Certificate
import V8Math.ScreenA121100Certificate
import V8Math.ScreenA118500Certificate
import V8Math.ScreenA114500Certificate
import V8Math.ScreenA111900Certificate
import V8Math.ScreenA109300Certificate
import V8Math.ScreenA106600Certificate
import V8Math.ScreenA104000Certificate
import V8Math.ScreenA102700Certificate
import V8Math.ScreenA101300Certificate
import V8Math.ScreenA100000Certificate
import V8Math.BandRowsBFirstComparisons
import V8Math.ScreenB577900Certificate
import V8Math.ScreenB570600Certificate
import V8Math.ScreenB564600Certificate
import V8Math.ScreenB558500Certificate
import V8Math.ScreenB552400Certificate
import V8Math.ScreenB546400Certificate
import V8Math.ScreenB541500Certificate
import V8Math.ScreenB536700Certificate
import V8Math.BandRowB531900

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 4500000
namespace V8.RealModel
noncomputable section

open ScreenGrid

theorem band_panel_A_upper {N : ℕ} (hN : 10^6 ≤ N)
    : bandUpperRows N bandPanelA := by
  intro r hr
  simp only [bandPanelA,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (band_row_606900 hN).1
  · exact (band_row_A537900 hN).1
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA482200Design screenA482200RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA433200Design screenA433200RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA387000Design screenA387000RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA353500Design screenA353500RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA322300Design screenA322300RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA294200Design screenA294200RiskBound_lt
  · simpa only [show (10:ℝ)^6 = 1000000 by norm_num,Nat.cast_ofNat] using band_row_A268900_upper hN
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA247400Design screenA247400RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA230300Design screenA230300RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA213700Design screenA213700RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA198400Design screenA198400RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA185700Design screenA185700RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA175400Design screenA175400RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA165100Design screenA165100RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA156000Design screenA156000RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA148300Design screenA148300RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA142000Design screenA142000RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA135500Design screenA135500RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA130300Design screenA130300RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA125000Design screenA125000RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA121100Design screenA121100RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA118500Design screenA118500RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA114500Design screenA114500RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA111900Design screenA111900RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA109300Design screenA109300RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA106600Design screenA106600RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA104000Design screenA104000RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA102700Design screenA102700RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA101300Design screenA101300RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenA100000Design screenA100000RiskBound_lt

theorem band_panel_B_upper {N : ℕ} (hN : 10^6 ≤ N)
    : bandUpperRows N bandPanelB := by
  intro r hr
  simp only [bandPanelB,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (band_row_606900 hN).1
  · exact (band_row_B599700 hN).1
  · exact (band_row_B592400 hN).1
  · exact (band_row_B585100 hN).1
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenB577900Design screenB577900RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenB570600Design screenB570600RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenB564600Design screenB564600RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenB558500Design screenB558500RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenB552400Design screenB552400RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenB546400Design screenB546400RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenB541500Design screenB541500RiskBound_lt
  · exact BandTableRow.risk_strict_of_checked_design hN _ (by decide +kernel) screenB536700Design screenB536700RiskBound_lt
  · exact (band_row_B531900 hN).1

end
end V8.RealModel