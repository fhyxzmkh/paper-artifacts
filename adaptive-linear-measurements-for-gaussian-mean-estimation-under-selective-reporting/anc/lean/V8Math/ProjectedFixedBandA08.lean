import V8Math.ProjectedFixedBandCertificate
import V8Math.ProjectedFixedRowA268900

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace V8.RealModel.QuadCheck

private theorem fixedBandRowA268900 : FixedRowCertificate 336125 14646 19171 ∧ FixedRowCertificate 268900 14836 19644 :=
  ⟨⟨fixedPriorCheckA268900,fixedRiskCheckA268900,fixedRiskArithmeticA268900⟩,
    ⟨fixedPriorCheckEqual268900,fixedRiskCheckEqual268900,fixedRiskArithmeticEqual268900⟩⟩

private theorem fixedBandRowA247400 : FixedRowCertificate 309250 14719 19345 ∧ FixedRowCertificate 247400 14910 19826 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA230300 : FixedRowCertificate 287875 14782 19497 ∧ FixedRowCertificate 230300 14974 19985 :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem fixedBandRowA213700 : FixedRowCertificate 267125 14849 19658 ∧ FixedRowCertificate 213700 15042 20153 :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem fixedBandPanelA08Checks {r : BandTableRow} (hr : r ∈ ((bandPanelA.drop 8).take 4)) :
    FixedBandExpandedCertificate 5 4 r ∧ FixedBandEqualCertificate r := by
  simp only [bandPanelA,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,
    List.take_zero,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact fixedBandRowA268900
  · exact fixedBandRowA247400
  · exact fixedBandRowA230300
  · exact fixedBandRowA213700

end V8.RealModel.QuadCheck
