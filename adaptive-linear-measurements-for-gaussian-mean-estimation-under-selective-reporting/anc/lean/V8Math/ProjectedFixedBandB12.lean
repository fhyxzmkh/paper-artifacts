import V8Math.ProjectedFixedBandCertificate

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace V8.RealModel.QuadCheck

private theorem fixedBandRowB531900 : FixedRowCertificate 759858 13981 17611 :=
  by decide +kernel

theorem fixedBandPanelB12Checks {r : BandTableRow} (hr : r ∈ ((bandPanelB.drop 12).take 1)) :
    FixedBandExpandedCertificate 10 7 r := by
  simp only [bandPanelB,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,
    List.take_zero,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl
  · exact fixedBandRowB531900

end V8.RealModel.QuadCheck
