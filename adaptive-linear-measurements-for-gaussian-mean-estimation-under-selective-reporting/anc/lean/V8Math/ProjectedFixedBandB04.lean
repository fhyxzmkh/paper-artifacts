import V8Math.ProjectedFixedBandCertificate

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace V8.RealModel.QuadCheck

private theorem fixedBandRowB577900 : FixedRowCertificate 825572 13918 17465 :=
  by decide +kernel

private theorem fixedBandRowB570600 : FixedRowCertificate 815143 13927 17487 :=
  by decide +kernel

private theorem fixedBandRowB564600 : FixedRowCertificate 806572 13935 17506 :=
  by decide +kernel

private theorem fixedBandRowB558500 : FixedRowCertificate 797858 13944 17525 :=
  by decide +kernel

theorem fixedBandPanelB04Checks {r : BandTableRow} (hr : r ∈ ((bandPanelB.drop 4).take 4)) :
    FixedBandExpandedCertificate 10 7 r := by
  simp only [bandPanelB,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,
    List.take_zero,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact fixedBandRowB577900
  · exact fixedBandRowB570600
  · exact fixedBandRowB564600
  · exact fixedBandRowB558500

end V8.RealModel.QuadCheck
