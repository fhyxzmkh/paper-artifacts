import V8Math.ProjectedFixedBandCertificate

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace V8.RealModel.QuadCheck

private theorem fixedBandRowB552400 : FixedRowCertificate 789143 13952 17544 :=
  by decide +kernel

private theorem fixedBandRowB546400 : FixedRowCertificate 780572 13960 17563 :=
  by decide +kernel

private theorem fixedBandRowB541500 : FixedRowCertificate 773572 13967 17579 :=
  by decide +kernel

private theorem fixedBandRowB536700 : FixedRowCertificate 766715 13974 17595 :=
  by decide +kernel

theorem fixedBandPanelB08Checks {r : BandTableRow} (hr : r ∈ ((bandPanelB.drop 8).take 4)) :
    FixedBandExpandedCertificate 10 7 r := by
  simp only [bandPanelB,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,
    List.take_zero,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact fixedBandRowB552400
  · exact fixedBandRowB546400
  · exact fixedBandRowB541500
  · exact fixedBandRowB536700

end V8.RealModel.QuadCheck
